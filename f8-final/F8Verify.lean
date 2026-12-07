import Mathlib
import F8Final

/-!
# F8Verify — R10 consolidated verification (ONE Lean process; F8Final.lean is frozen and untouched)

Lean itself checks that the certified theorem has the intended type, so certification does not depend
on how a `#check` happens to be printed. This single file imports the (very large) certified dependency
environment ONCE and contains, in one process:
  * positive assertions: `EulerGood` is the set A of HHKK Theorem 1.1, and `F8Final.euler_1747_unconditional`
    has exactly the stated type;
  * negative control A (wrong conclusion) and B (extra hypothesis): each is elaborated INSIDE this process and
    must be rejected with a *type-mismatch* diagnostic that names the intended wrong fragment (an unrelated
    error cannot satisfy the control);
  * negative control C (unauthorized axiom): the axiom `F8Verify.NegC.cheat` exists ONLY in this verification
    file (never in F8Final or its dependency environment); the declaration-specific axiom report of
    `F8Verify.NegC.t` must be REJECTED by the allow-list in `.github/scripts/f8u_verify_gate.py`, while the
    positive assertions keep only {propext, Classical.choice, Quot.sound}.
`F8V PROGRESS` markers carry monotonic milliseconds so that a timeout still leaves timing evidence.

Target: HHKK Theorem 1.1 (hexagon:2611.00370v1): "Every positive integer n ≡ 2 (mod 4) admits a
decomposition n = a + b, a, b ∈ A", with A = {a ∈ ℤ>0 : p ∣ a ⟹ p ≡ 1 (mod 4)} (p prime).
-/

open Lean Elab Command Term Meta

/-- progress / timing marker (plain info message, appears in the compiler output as it is produced) -/
elab "#f8v_mark " s:str : command => do
  let t ← IO.monoMsNow
  logInfo m!"F8V PROGRESS {s.getString} mono_ms={t}"

/-- A negative control: `#f8v_reject "A" (stmt) := term expecting "frag1" "frag2"` elaborates `term` against `stmt`
    inside this process. It must FAIL with a type mismatch whose message contains both fragments. -/
elab "#f8v_reject " tag:str "(" stmt:term ")" " := " pf:term " expecting " k1:str k2:str : command => do
  liftTermElabM do
    let ty ← withoutErrToSorry (elabType stmt)
    let r ← try
        let _ ← withoutErrToSorry (elabTermEnsuringType pf ty)
        pure (none : Option String)
      catch e => pure (some (← e.toMessageData.toString))
    let has (msg frag : String) : Bool := (msg.splitOn frag).length > 1
    match r with
    | none => throwError "F8V CONTROL {tag.getString} WAS ACCEPTED (the verification harness is not trustworthy)"
    | some msg =>
      if (has msg.toLower "mismatch") && has msg k1.getString && has msg k2.getString then
        let t ← IO.monoMsNow
        logInfo m!"F8V CONTROL {tag.getString} REJECTED (type mismatch naming {k1.getString} and {k2.getString}) mono_ms={t}"
      else
        throwError "F8V CONTROL {tag.getString} was rejected for an UNEXPECTED reason: {msg}"

#f8v_mark "start (imports loaded; first command)"

namespace F8Verify

/-- `EulerGood` is, definitionally, the set A of HHKK Theorem 1.1. -/
theorem eulerGood_is_A (a : ℕ) :
    Euler1747.EulerGood a ↔ (0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p % 4 = 1) := Iff.rfl

/-- The certified theorem has exactly this type. -/
theorem statement_matches :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Final.euler_1747_unconditional

/-- helper for control B: a theorem that carries an additional hypothesis (derived from the certified one). -/
theorem negB_extra (n : ℕ) (h : n % 4 = 2) (_hbig : 100 < n) :
    ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Final.euler_1747_unconditional n h

end F8Verify

#f8v_mark "positive assertions elaborated"

#print axioms F8Verify.eulerGood_is_A
#print axioms F8Verify.statement_matches

-- NEGATIVE CONTROL A: wrong conclusion (n % 4 = 0) must be rejected with a type mismatch.
#f8v_reject "A" (∀ n : ℕ, n % 4 = 0 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n)
  := F8Final.euler_1747_unconditional expecting "n % 4 = 0" "n % 4 = 2"

-- NEGATIVE CONTROL B: an additional hypothesis must be rejected with a type mismatch.
#f8v_reject "B" (∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n)
  := F8Verify.negB_extra expecting "100 < n" "n % 4 = 2"

#f8v_mark "controls A and B finished"

-- NEGATIVE CONTROL C: unauthorized axiom, declared ONLY here. This file compiles; the gate must REJECT the report below.
axiom F8Verify.NegC.cheat :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n
theorem F8Verify.NegC.t :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Verify.NegC.cheat
#print axioms F8Verify.NegC.t

#f8v_mark "DONE"
