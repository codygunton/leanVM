module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# An inlined `F64::pow` of `walk::<Segment>` (x86-64): the loop

`g^e` by square-and-multiply, low bit first, inlined in `Log2Ceil` and `WindowsExp` (the same code:
the exponent in RAX:RCX, the base in RDX, the result in R14, the product's lookup `.LCPI520_0`).
Its terms are `Log2Ceil.Pow`'s (`bitC`, `loS`, `hiS`, `doneC`, `resS`, `σL`, `σO`) over the ghosts
`24`, `25` (the exponent), `26` (the base), `28` (the result).

- `PH`, `PD`: at the loop's head, the exponent `e > 0`, the result times the base's power the
  target's; at its end, the target in ghost 28;
- `PowWalk`: a head cut's walk, its two states (the exponent's bit clear, set), each to the end or
  back to the head;
- `pow_run`: from the head, the end, or a stop entry; `lane_pow`: the end's word is `g^μ`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre KeptG lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow (bitC loS hiS doneC resS σL σO bitC_eval
  half_eval doneC_eval resS_eval sq_eval powAcc_turn)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.FieldE (mul64 square64)
open ProverX64V3Clmul.Pool.GPowers (powAcc)

@[expose] public section

/-- **At the loop's head**: the exponent `e` (ghost 24, its high word 25 zero), the base `b`
(ghost 26) and the result `r` (ghost 28) with `powAcc r b e = powAcc 1 2 μ`. -/
def PH [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (R : (Nat → BitVec 64) → Prop)
    (mu e : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr s' (fun _ ↦ True) g m ∧ R g ∧ g 24 = BitVec.ofNat 64 e ∧ g 25 = 0#64 ∧
    powAcc (g 28) (g 26) e = powAcc 1#64 2#64 mu

/-- **At the loop's end**: `g^μ`'s word in ghost 28. -/
def PD [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (R : (Nat → BitVec 64) → Prop)
    (mu : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr s' (fun _ ↦ True) g m ∧ R g ∧ g 28 = powAcc 1#64 2#64 mu

/-- **The loop's walk** from the head `A`: its two states `S false` (the exponent's low bit clear)
and `S true` (set), each to the end `D` when the halved exponent is `0`, else back to `A`. -/
def PowWalk [Host] (k : Nat) (m0 : MachineData) (O : BitVec 64 → Prop) (A D : Cut2)
    (S : Bool → SState) : Prop :=
  ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {R : MachineState → Prop}, At2 k m0 8 O NoH A P g st →
    (∀ (set : Bool) st', Match (A.envAt k g st.data) (S set) st'.data →
      doneC.eval (A.envAt k g st.data) = true → bitC.eval (A.envAt k g st.data) = !set →
      st'.pc = Host.addrOf (k + D.i) → Eventually (step1 Host.exe) R st') →
    (∀ (set : Bool) st', Match (A.envAt k g st.data) (S set) st'.data →
      doneC.eval (A.envAt k g st.data) = false → bitC.eval (A.envAt k g st.data) = !set →
      st'.pc = Host.addrOf (k + A.i) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st

end

public section

/-- **`g^μ`'s word** is `F64::pow`'s loop from `1` and `2`. -/
theorem lane_pow (mu : Nat) :
    (LeanVM.Parameters.ofK (LeanVM.Parameters.g ^ mu)).c0.lane.toBitVec = powAcc 1#64 2#64 mu := by
  rw [← Log2Ceil.Pow.kOf_pow_g]
  rfl

variable [Host] {k : Nat}

/-- **The power's loop** from its head `A` with the exponent `e > 0` below `2^64`: at its end `D`
with `g^μ`'s word in ghost 28, or a stop entry. The piece `X` writes the frame ranges `fr`, its
machine stepped to `s'` (the entry's own ranges); `R` a fact of the ghosts other than the loop's;
the cuts' regions after the frame and the segment `restA`, `restD`, the `p` first of `D`'s old. -/
theorem pow_run {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} (L : LPre X fr os)
    {s' : SegMem GPow} (hown : s'.seg.own = X.d.s.seg.own) {R : (Nat → BitVec 64) → Prop}
    (hR : ∀ g g' : Nat → BitVec 64, (∀ j, j ≠ 24 → j ≠ 25 → j ≠ 26 → j ≠ 28 → g' j = g j) →
      R g → R g')
    {A D : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = PutKit.rs ++ restA)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : Bool → SState} {pA pD : Nat}
    (wA : PowWalk k X.d.m0 (Out X.d) A D S)
    (okA : ∀ set, edgeOk2 (σL set) A A pA (S set) [] = true ∧
      A.dirty.all (covered (σL set) [] A A) = true)
    (okD : ∀ set, edgeOk2 (σO set) A D pD (S set) [] = true ∧
      A.dirty.all (covered (σO set) [] A D) = true)
    (frA : ∀ {g d}, Fresh2 X.d.m0 d (Out X.d) A g pA)
    (frD : ∀ {g d}, Fresh2 X.d.m0 d (Out X.d) D g pD)
    (alA : ∀ {g : Nat → BitVec 64} {d : MachineData},
      ∀ q ∈ A.aliases, q.1.eval (A.envAt k g d) = (A.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (alD : ∀ {g : Nat → BitVec 64} {d : MachineData},
      ∀ q ∈ D.aliases, q.1.eval (D.envAt k g d) = (D.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (bdA : ∀ {g : Nat → BitVec 64}, Gh X g → ∀ {d : MachineData},
      ∀ q ∈ A.bounds, (q.1.eval (A.envAt k g d)).toNat < q.2)
    (bdD : ∀ {g : Nat → BitVec 64}, Gh X g → ∀ {d : MachineData},
      ∀ q ∈ D.bounds, (q.1.eval (D.envAt k g d)).toNat < q.2) {mu : Nat} :
    ∀ e, ∀ {g : Nat → BitVec 64} {st : MachineState}, 0 < e → e < 2 ^ 64 →
      At2 k X.d.m0 8 (Out X.d) NoH A (PH X fr s' R mu e) g st →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k X.d.m0 8 (Out X.d) NoH D
        (PD X fr s' R mu) g' st') ∨ AtStop st') st := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro g st he0 he hA
  obtain ⟨hP, hRg, h24, h25, hinv⟩ := hA.p
  have hg := hP.1
  have hd := doneC_eval (env := A.envAt k g st.data) h24 he h25
  have hb := bitC_eval (env := A.envAt k g st.data) h24
  have hh := half_eval (env := A.envAt k g st.data) h24 he h25
  have hσL : ∀ set, ∀ j, KeptG j → (σL set).lookup j = none := fun _ ↦
    lookup_none (ks := [24, 25, 26, 28]) rfl (by decide)
  have hσO : ∀ set, ∀ j, KeptG j → (σO set).lookup j = none := fun _ ↦
    lookup_none (ks := [28]) rfl (by decide)
  have hRL : ∀ set, R (gOf (σL set) (A.envAt k g st.data)) := fun set ↦
    hR g _ (fun j h4 h5 h6 h8 ↦ by
      simp only [gOf, sv, σL, List.lookup, beq_eq_false_iff_ne.2 h4, beq_eq_false_iff_ne.2 h5,
        beq_eq_false_iff_ne.2 h6, beq_eq_false_iff_ne.2 h8, Option.getD_none]
      rfl) hRg
  have hRO : ∀ set, R (gOf (σO set) (A.envAt k g st.data)) := fun set ↦
    hR g _ (fun j _ _ _ h8 ↦ by
      simp only [gOf, sv, σO, List.lookup, beq_eq_false_iff_ne.2 h8, Option.getD_none]
      rfl) hRg
  -- One turn of `powAcc`.
  have turn : ∀ set : Bool, (set = true ↔ e % 2 = 1) →
      powAcc ((resS set).eval (A.envAt k g st.data))
        ((ProverX64V3Clmul.Field.Inv.sqT (.var 26)).eval (A.envAt k g st.data)) (e / 2) =
        powAcc 1#64 2#64 mu := fun set hs ↦ by
    rw [resS_eval, sq_eval, ← hinv, powAcc_turn (g 28) (g 26) (e := e) (by omega)]
    show powAcc (if set then mul64 (g 28) (g 26) else g 28) (square64 (g 26)) (e / 2) =
      powAcc (if e % 2 = 1 then mul64 (g 28) (g 26) else g 28) (square64 (g 26)) (e / 2)
    by_cases h1 : e % 2 = 1
    · simp only [hs.2 h1, h1, ↓reduceIte]
    · have hs1 : set = false := by
        cases set
        · rfl
        · exact absurd (hs.1 rfl) h1
      simp only [hs1, h1, Bool.false_eq_true, ↓reduceIte]
  have hset : ∀ set : Bool, bitC.eval (A.envAt k g st.data) = !set → (set = true ↔ e % 2 = 1) :=
    fun set h ↦ by
      rw [hb] at h
      cases set
      · have : e % 2 = 0 := of_decide_eq_true h
        constructor <;> intro h' <;> first | cases h' | omega
      · have : ¬ e % 2 = 0 := of_decide_eq_false h
        exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  refine wA hA (fun set st' hm hdn hbt hpc ↦ ?_) fun set st' hm hdn hbt hpc ↦ ?_
  · -- To the end: the exponent halved to `0`.
    rw [hd] at hdn
    have h0 : e / 2 = 0 := of_decide_eq_true hdn
    have hgO : Gh X (gOf (σO set) (A.envAt k g st.data)) := hg.over L.ex (hσO set)
    exact .done _ (.inl ⟨_, PutKit.frame_leaf L (A := A) (B := D) (restA := restA) hArs hArsp hA
      (P' := PD X fr s' R mu) (fun h ↦ h.1) hown (σ := σO set) (lim := []) (p := pD)
      (okD set).1 (by rw [List.append_nil]; exact (okD set).2) (fun q hq ↦ by cases hq) hgO hm
      hpc frD alD (bdD hgO) fun hP' ↦ ⟨hP', hRO set, by
        have := turn set (hset set hbt)
        rw [h0, Pool.GPowers.powAcc_zero] at this
        exact this⟩⟩)
  · -- Back to the head: the halved exponent.
    rw [hd] at hdn
    have hpos : 0 < e / 2 := by have := of_decide_eq_false hdn; omega
    have hgL : Gh X (gOf (σL set) (A.envAt k g st.data)) := hg.over L.ex (hσL set)
    exact ih (e / 2) (by omega) hpos (by omega)
      (PutKit.frame_leaf L (A := A) (B := A) (restA := restA) hArs hArsp hA
        (P' := PH X fr s' R mu (e / 2)) (fun h ↦ h.1) hown (σ := σL set) (lim := []) (p := pA)
        (okA set).1 (by rw [List.append_nil]; exact (okA set).2) (fun q hq ↦ by cases hq) hgL hm
        hpc frA alA (bdA hgL) fun hP' ↦ ⟨hP', hRL set, hh.1, hh.2, turn set (hset set hbt)⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.PowKit
