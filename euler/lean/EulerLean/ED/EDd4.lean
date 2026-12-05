import EDd3

/-!
# EDd4.lean : the Weil-invariant obstruction half of `EvenConn` (unconditional)

PROVED here:
* `step_chi` : along a Hecke edge of norm `n` (odd, prime to `p`) the character `chiY` is multiplied by the Legendre symbol
  `(n/p)`.
* `step2_chi` : two edges leave `chiY` unchanged.
* `reach_chi` : `Step2`-reachable vertices have equal `chiY`.
* `evenConn_iff` : `EvenConn n` is EQUIVALENT to "two vertices are `Step2`-reachable iff they have the same `chiY`".

So every connected component of the two-step Hecke graph lies inside one fibre of `chiY` (this is `reach_chi`, a theorem);
`EvenConn` is exactly the converse: each fibre of `chiY` is a single component.  This is the finite-level shadow of the
Weil-pairing invariant of Codogni-Lido, Definition 1.5 / Theorem 1.6.  `EvenConn` itself remains unproved here.
-/

namespace EDd4
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

theorem step_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y' : SectionA3b.Yp p h2 xs ys hxy)
    (hs : EDd3.Step p h2 xs ys hxy n y y') :
    SectionA4k.chiY p h2 xs ys hxy y'
      = ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) * SectionA4k.chiY p h2 xs ys hxy y := by
  obtain ⟨g, x, rfl, hx, rfl⟩ := hs
  simp only [EDd3.vtx]
  rw [SectionA4k.chiY_mk, SectionA4k.chiY_mk, map_mul, Units.val_mul,
    ← SectionA4k.chiP_rhoT p h2 xs ys hxy hx hpn]
  push_cast; ring

theorem chi_sq_one (n : ℕ) (hpn : ¬ p ∣ n) :
    ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) * ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) = 1 := by
  have hn : (n : ZMod p) ≠ 0 := by
    intro h
    exact hpn ((ZMod.natCast_eq_zero_iff n p).1 h)
  rcases quadraticChar_dichotomy hn with h | h <;> rw [h] <;> norm_num

theorem step2_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y'' : SectionA3b.Yp p h2 xs ys hxy)
    (hs : EDd3.Step2 p h2 xs ys hxy n y y'') :
    SectionA4k.chiY p h2 xs ys hxy y'' = SectionA4k.chiY p h2 xs ys hxy y := by
  obtain ⟨y', s1, s2⟩ := hs
  rw [step_chi p h2 xs ys hxy n hpn _ _ s2, step_chi p h2 xs ys hxy n hpn _ _ s1, ← mul_assoc,
    chi_sq_one p n hpn, one_mul]

theorem reach_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y' : SectionA3b.Yp p h2 xs ys hxy)
    (hr : Relation.ReflTransGen (EDd3.Step2 p h2 xs ys hxy n) y y') :
    SectionA4k.chiY p h2 xs ys hxy y' = SectionA4k.chiY p h2 xs ys hxy y := by
  induction hr with
  | refl => rfl
  | tail _ hs ih => rw [step2_chi p h2 xs ys hxy n hpn _ _ hs, ih]

theorem evenConn_iff (n : ℕ) (hpn : ¬ p ∣ n) :
    EDd3.EvenConn p h2 xs ys hxy n ↔
      ∀ g g' : SectionA2.PGL2 p,
        Relation.ReflTransGen (EDd3.Step2 p h2 xs ys hxy n) (EDd3.vtx p h2 xs ys hxy g) (EDd3.vtx p h2 xs ys hxy g')
          ↔ SectionA4k.chiY p h2 xs ys hxy (EDd3.vtx p h2 xs ys hxy g)
              = SectionA4k.chiY p h2 xs ys hxy (EDd3.vtx p h2 xs ys hxy g') := by
  constructor
  · intro hE g g'
    exact ⟨fun hr => (reach_chi p h2 xs ys hxy n hpn _ _ hr).symm, hE g g'⟩
  · intro h g g' hc
    exact (h g g').2 hc

end EDd4

#print axioms EDd4.step_chi
#print axioms EDd4.step2_chi
#print axioms EDd4.reach_chi
#print axioms EDd4.evenConn_iff
#print axioms EDd4.chi_sq_one
