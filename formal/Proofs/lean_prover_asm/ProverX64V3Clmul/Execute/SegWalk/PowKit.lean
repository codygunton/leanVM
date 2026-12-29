module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# An inlined `F64::pow` of `walk::<Segment>` (x86-64): the loop over a head cut

`g^e` by square-and-multiply, low bit first, inlined in `Log2Ceil` and `WindowsExp` (the same code:
the exponent in RAX:RCX, the base in RDX, the result in R14, the product's lookup `.LCPI520_0`).
The cut form of `Execute.GPowLoop`'s loop: its terms are `Log2Ceil.Pow`'s (`bitC`, `loS`, `hiS`,
`doneC`: `GPowLoop`'s over the ghosts `24`, `25`; `resS`, `σL`, `σO`) over the ghosts `24`, `25`
(the exponent), `26` (the base), `28` (the result), and `pow_run` is `GPowLoop.pow_ind` over a
head cut.

- `PH`, `PD`: at the loop's head, the exponent `e > 0`, the result times the base's power the
  target's; at its end, the target in ghost 28;
- `PowWalk`: a head cut's walk, its two states (the exponent's bit clear, set), each to the end or
  back to the head;
- `pow_run`: from the head, the end, or a stop entry; `lane_pow`: the end's word is `g^μ`'s
  (`GPowLoop.powAcc_lane`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre KeptG lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow (bitC loS hiS doneC resS σL σO bitC_eval
  half_eval doneC_eval resS_eval sq_eval)
open ProverX64V3Clmul.Execute.GPowLoop (turnR pow_ind powAcc_lane)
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
def PowWalk [Host] (ρ : RunCfg) (k : Nat) (m0 : MachineData) (O : BitVec 64 → Prop) (A D : Cut2)
    (S : Bool → SState) : Prop :=
  ∀ {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {R : MachineState → Prop}, At2 k m0 8 O NoH A P g st → A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g →
    (∀ (set : Bool) st', Match (A.envAt k g st.data) (S set) st'.data →
      doneC.eval (A.envAt k g st.data) = true → bitC.eval (A.envAt k g st.data) = !set →
      st'.pc = Host.addrOf (k + D.i) → Eventually ρ.tr R st') →
    (∀ (set : Bool) st', Match (A.envAt k g st.data) (S set) st'.data →
      doneC.eval (A.envAt k g st.data) = false → bitC.eval (A.envAt k g st.data) = !set →
      st'.pc = Host.addrOf (k + A.i) → Eventually ρ.tr R st') →
    Eventually ρ.tr R st

/-- At the head in `pow_ind`'s terms: the exponent `e`, the result `r`, the base `b`. -/
def PI [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (R : (Nat → BitVec 64) → Prop)
    (e : Nat) (r b : BitVec 64) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr s' (fun _ ↦ True) g m ∧ R g ∧ g 24 = BitVec.ofNat 64 e ∧ g 25 = 0#64 ∧ g 28 = r ∧
    g 26 = b

/-- At the end in `pow_ind`'s terms: the result `v`. -/
def PE [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (R : (Nat → BitVec 64) → Prop)
    (v : BitVec 64) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr s' (fun _ ↦ True) g m ∧ R g ∧ g 28 = v

end

public section

/-- **`g^μ`'s word** is `F64::pow`'s loop from `1` and `2`. -/
theorem lane_pow (mu : Nat) :
    (LeanVM.Parameters.ofK (LeanVM.Parameters.g ^ mu)).c0.lane.toBitVec = powAcc 1#64 2#64 mu := by
  rw [← powAcc_lane, show (LeanVM.Parameters.ofK (LeanVM.Parameters.g ^ mu)).c0.lane.toNat =
    (LeanVM.Parameters.ofK (LeanVM.Parameters.g ^ mu)).c0.lane.toBitVec.toNat from rfl,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **The power's loop** from its head `A` with the exponent `e > 0` below `2^64`: at its end `D`
with `g^μ`'s word in ghost 28, or a stop entry. The piece `X` writes the frame ranges `fr`, its
machine stepped to `s'` (the entry's own ranges); `R` a fact of the ghosts other than the loop's;
the cuts' regions after the frame and the segment `restA`, `restD`, the `p` first of `D`'s old. -/
theorem pow_run {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} (L : LPre X fr os)
    {s' : SegMem GPow} (hown : s'.seg.own = X.d.s.seg.own) {R : (Nat → BitVec 64) → Prop}
    (hR : ∀ g g' : Nat → BitVec 64, (∀ j, j ≠ 24 → j ≠ 25 → j ≠ 26 → j ≠ 28 → g' j = g j) →
      R g → R g')
    {A D : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = PutKit.rs ++ restA)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (cA : ∀ {g : Nat → BitVec 64}, Gh X g → ∀ {d : DataMem}, A.In (ρ.Rd d) (ρ.Wr d) g) {S : Bool → SState} {pA pD : Nat}
    (wA : PowWalk ρ k X.d.m0 (Out X.d) A D S)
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
      Eventually ρ.tr (fun st' ↦ (∃ g', At2 k X.d.m0 8 (Out X.d) NoH D
        (PD X fr s' R mu) g' st') ∨ ρ.Stp st') st := by
  have hσL : ∀ set, ∀ j, KeptG j → (σL set).lookup j = none := fun _ ↦
    lookup_none (ks := [24, 25, 26, 28]) rfl (by decide)
  have hσO : ∀ set, ∀ j, KeptG j → (σO set).lookup j = none := fun _ ↦
    lookup_none (ks := [28]) rfl (by decide)
  -- One turn, `GPowLoop.pow_ind`'s, from the head with the exponent `e`, the result `r`, the
  -- base `b`.
  have turn : ∀ e r b st, e ≠ 0 → e < 2 ^ 64 →
      (∃ g, At2 k X.d.m0 8 (Out X.d) NoH A (PI X fr s' R e r b) g st) →
      Eventually ρ.tr (fun st' ↦ ρ.Stp st' ∨
        (e / 2 = 0 ∧ ∃ g, At2 k X.d.m0 8 (Out X.d) NoH D (PE X fr s' R (turnR e r b)) g st') ∨
        (e / 2 ≠ 0 ∧ ∃ g, At2 k X.d.m0 8 (Out X.d) NoH A
          (PI X fr s' R (e / 2) (turnR e r b) (square64 b)) g st')) st := by
    rintro e r b st he0 hlt ⟨g, hA⟩
    obtain ⟨hP, hRg, h24, h25, h28, h26⟩ := hA.p
    have hg := hP.1
    set env := A.envAt k g st.data with henv
    have hd := doneC_eval (env := env) h24 hlt h25
    have hb := bitC_eval (env := env) h24
    have hh := half_eval (env := env) h24 hlt h25
    have hRL : ∀ set, R (gOf (σL set) env) := fun set ↦
      hR g _ (fun j h4 h5 h6 h8 ↦ by
        simp only [gOf, sv, σL, List.lookup, beq_eq_false_iff_ne.2 h4, beq_eq_false_iff_ne.2 h5,
          beq_eq_false_iff_ne.2 h6, beq_eq_false_iff_ne.2 h8, Option.getD_none]
        rfl) hRg
    have hRO : ∀ set, R (gOf (σO set) env) := fun set ↦
      hR g _ (fun j _ _ _ h8 ↦ by
        simp only [gOf, sv, σO, List.lookup, beq_eq_false_iff_ne.2 h8, Option.getD_none]
        rfl) hRg
    -- The leaf's bit, the turn's result.
    have hset : ∀ set : Bool, bitC.eval env = !set → (set = true ↔ e % 2 = 1) := fun set h ↦ by
      rw [hb] at h
      cases set
      · have : e % 2 = 0 := of_decide_eq_true h
        constructor <;> intro h' <;> first | cases h' | omega
      · have : ¬ e % 2 = 0 := of_decide_eq_false h
        exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    have hres : ∀ set : Bool, (set = true ↔ e % 2 = 1) → (resS set).eval env = turnR e r b :=
      fun set hs ↦ by
        rw [resS_eval]
        show (if set then mul64 (g 28) (g 26) else g 28) = _
        rw [h28, h26]
        cases set
        · have : ¬ e % 2 = 1 := fun h ↦ absurd (hs.2 h) Bool.false_ne_true
          simp [turnR, this]
        · simp [turnR, hs.1 rfl]
    have hsq : (ProverX64V3Clmul.Field.Inv.sqT (.var 26)).eval env = square64 b := by
      rw [sq_eval]
      show square64 (g 26) = _
      rw [h26]
    refine wA hA (cA hg) (fun set st' hm hdn hbt hpc ↦ ?_) fun set st' hm hdn hbt hpc ↦ ?_
    · -- To the end: the exponent halved to `0`.
      rw [hd] at hdn
      have hgO : Gh X (gOf (σO set) env) := hg.over L.ex (hσO set)
      exact .done _ (.inr (.inl ⟨of_decide_eq_true hdn, _, PutKit.frame_leaf L (A := A) (B := D)
        (restA := restA) hArs hArsp hA (P' := PE X fr s' R (turnR e r b)) (fun h ↦ h.1) hown
        (σ := σO set) (lim := []) (p := pD) (okD set).1
        (by rw [List.append_nil]; exact (okD set).2) (fun q hq ↦ by cases hq) hgO hm hpc frD alD
        (bdD hgO) fun hP' ↦ ⟨hP', hRO set, hres set (hset set hbt)⟩⟩))
    · -- Back to the head: the halved exponent.
      rw [hd] at hdn
      have hgL : Gh X (gOf (σL set) env) := hg.over L.ex (hσL set)
      exact .done _ (.inr (.inr ⟨of_decide_eq_false hdn, _, PutKit.frame_leaf L (A := A) (B := A)
        (restA := restA) hArs hArsp hA (P' := PI X fr s' R (e / 2) (turnR e r b) (square64 b))
        (fun h ↦ h.1) hown (σ := σL set) (lim := []) (p := pA) (okA set).1
        (by rw [List.append_nil]; exact (okA set).2) (fun q hq ↦ by cases hq) hgL hm hpc frA alA
        (bdA hgL) fun hP' ↦ ⟨hP', hRL set, hh.1, hh.2, hres set (hset set hbt), hsq⟩⟩))
  intro e g st he0 he hA
  obtain ⟨hP, hRg, h24, h25, hinv⟩ := hA.p
  refine (pow_ind (Z := ρ.Stp)
    (H := fun e r b st ↦ ∃ g, At2 k X.d.m0 8 (Out X.d) NoH A (PI X fr s' R e r b) g st)
    (D := fun v st ↦ ∃ g, At2 k X.d.m0 8 (Out X.d) NoH D (PE X fr s' R v) g st) turn e (g 28) (g 26)
    st (by omega) he
    ⟨g, PutKit.at2_withP hA ⟨hP, hRg, h24, h25, rfl, rfl⟩⟩).monoR fun st' h ↦ ?_
  rcases h with h | ⟨g', hD⟩
  · exact .inr h
  · obtain ⟨hP', hR', h28'⟩ := hD.p
    exact .inl ⟨g', PutKit.at2_withP hD ⟨hP', hR', h28'.trans hinv⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.PowKit
