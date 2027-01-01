module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.State
public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Run
import all ProverX64V3Clmul.Whir.FoldMsg.Task.State
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Walks

/-!
# `fold_and_msg_lsb`'s chunk closure: its calls (x86-64)

- `callX`: a call from a walk's leaf to the cut at its return, for a callee whose writes are in the frame's ranges `clim` or in the outer memory;
- `stage_pre`, `callS`: **the inner closure** folds stage `s`, to the chunks or to the frame;
- `copyM`, `callC`: **`memcpy`** copies `len` bytes of the stage from the frame to a chunk.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.Whir.ChunkWalk (wordAt_of_bytes)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq F192sAt f192Byte accW in_of noWrap_sub noH num_eq byteOf_inj)

set_option Elab.async false

public section

variable [Host] {A : TaskAt} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {m : MachineData} {s k ka kb : Nat} {h : Bool} {tr : MachineState → (MachineState → Prop) → Prop}

/-! ## The frame -/

/-- The bytes `lo` to `hi` of the frame. -/
@[expose] def Fr (A : TaskAt) (m : MachineData) (lo hi : Nat) (q : BitVec 64) : Prop := (gA A m 17).toNat + lo ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + hi

theorem fr_of (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) {o n : Nat} (ho : o + n ≤ 12760) (h0 : 0 < n) {q : BitVec 64} (hq : InRange (gA A m 17 + BitVec.ofNat 64 o) n q) :
    Fr A m o (o + n) q := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  have e := p4 o (by omega)
  have := (Sym.inRange_iff (by rw [e]; omega)).1 hq
  unfold Fr
  omega

/-- The ranges of the frame that a step writes. -/
theorem lim0 {A' : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hR : Regs (cx A S m) A' g) (hlow : ∀ j < 55, g j = gA A m j) {o L : Nat} {q : BitVec 64} :
    InLim (A'.envAt k g d) [(0, o, L)] q ↔ Fr A m o L q := by
  have h0 : (A'.regions g)[0]? = some (g 17, 12760) := by rw [Cut.regions_get, hR.fr]; rfl
  have h17 := hlow 17 (by decide)
  constructor
  · rintro ⟨p, hq, b, sz, hr, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hr h1 h2
    have hr : (A'.regions g)[0]? = some (b, sz) := hr
    rw [h0] at hr
    cases hr
    rw [h17] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, List.mem_singleton_self _, _, _, h0, by rw [h17]; exact h1, by rw [h17]; exact h2⟩

theorem ptr0 {A' : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hR : Regs (cx A S m) A' g) (hlow : ∀ j < 55, g j = gA A m j) (n : Nat) :
    (Sym.ptr 0 (n : Int)).eval (A'.envAt k g d) = gA A m 17 + BitVec.ofNat 64 n := by
  have h0 : (A'.regions g)[0]? = some (g 17, 12760) := by rw [Cut.regions_get, hR.fr]; rfl
  show (A'.envAt k g d).base 0 + BitVec.ofInt 64 (n : Int) = _
  rw [Env.base_eq h0, hlow 17 (by decide), BitVec.ofInt_natCast]

/-- The second length is the word above the return address. -/
theorem al_arg {C : Cut2} (hC : C.rs = rsB) (ha : C.aliases = argA) {g : Nat → BitVec 64} {d : MachineData} (hl : ∀ j < 55, g j = gA A m j) :
    ∀ q ∈ C.aliases, q.1.eval (C.envAt k g d) = (C.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  rw [ha] at hq
  rw [List.mem_singleton.mp hq]
  have h0 : (C.regions g)[0]? = some (g 17, 12760) := by rw [Cut.regions_get, hC]; rfl
  have h2 : (C.regions g)[2]? = some (g 18, 8) := by rw [Cut.regions_get, hC]; rfl
  show (C.envAt k g d).base 0 + BitVec.ofInt 64 ((12760 : Nat) : Int) = (C.envAt k g d).base 2 + BitVec.ofInt 64 0
  rw [Env.base_eq h0, Env.base_eq h2, hl 17 (by decide), hl 18 (by decide), BitVec.ofInt_natCast, show (12760 : Nat) = 12752 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, gA_fixed.base]
  exact (BitVec.add_zero _).symm

/-- **A call.** -/
theorem callX {A' C : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 12752 (cx A S m).Out noH A' P g st) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data) {l : Label} (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call l C.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (hspec : SpecR tr (Kraken.label! l) Pc Qc) (hPc : Pc st1.data) {σ : List (Nat × Sym)} {resM lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] resM A' C 5 T lim clim [] = true) (hcov : (A'.dirty ++ lim ++ clim).all (covered σ (exOf [] resM) A' C) = true) (hb : A'.born = [])
    (hC : C.rs = rsB ∧ C.aliases = argA ∧ C.bounds = []) (hlow : ∀ d2, ∀ j < 55, gC σ [] resM (A'.envAt k g st.data) d2 j = gA A m j)
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data → SameOutside st1.data.dmem st2.data.dmem (fun a ↦ InLim (A'.envAt k g st.data) clim a ∨ (cx A S m).Out a) ∧ Saved st1.data st2.data ∧
      P' (gC σ [] resM (A'.envAt k g st.data) st2.data) st2.data) : Eventually tr (AtT k (cx A S m) C P') st1 := by
  refine (At2.callR (B := C) (σ := σ) (res := []) (resM := resM) (p := 5) (lim := lim) (clim := clim) (cp := []) (H' := noH) (P' := P') (Rc := (cx A S m).Out) hA hm hpc hspec hPc rfl hok
    fun st2 hq ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  obtain ⟨h1, h2, h3⟩ := hQ st2 hq
  refine ⟨⟨fun q hn ↦ h1 q fun hq ↦ hn (hq.imp_right .inl), fun q hs ↦ .inl hs, fun r b n hr i hi hs ↦ hA.outer r b n hr (by rw [hb]; exact List.not_mem_nil) i hi hs, h2.2, h2.1⟩,
    fun c hc ↦ (by cases hc), fresh2_none (by rw [hC.1]; decide), al_arg hC.1 hC.2.1 (hlow _), fun q hq ↦ (by rw [hC.2.2] at hq; cases hq), fun a ha ↦ ?_, h3⟩
  exact ha.elim (fun ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov ha)) fun ha ↦ ha.elim

/-! ## The inner closure -/

/-- Its arguments for stage `s`. -/
@[expose] def stg (A : TaskAt) (m : MachineData) (h : Bool) (s : Nat) : StageAt where
  out := gA A m 17 + BitVec.ofNat 64 320
  env := gA A m 17 + BitVec.ofNat 64 280
  fp := A.fp
  bp := A.bp
  N := A.N
  rp := A.rp
  fo := if h then gA A m 17 + BitVec.ofNat 64 416 else D A false s
  bo := if h then gA A m 17 + BitVec.ofNat 64 6560 else D A true s
  k := cnt A s
  s := A.s + 512 * s

/-- An output is stage `s` of a chunk, or a buffer of the frame. -/
theorem out_at (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) (t : Bool) {q : BitVec 64} (hq : InRange (if t then (stg A m h s).bo else (stg A m h s).fo) (24 * cnt A s) q) :
    if h then Fr A m (bufO t) (bufO t + 24 * cnt A s) q else ∃ i < 24 * cnt A s, q = D A t s + BitVec.ofNat 64 i := by
  have hc := cnt_le hs
  cases h
  · refine ⟨_, hq, ?_⟩
    cases t <;> exact (BarFix.at_off _ _).symm
  · cases t
    · exact fr_of hp hS (o := 416) (by omega) (by omega) hq
    · exact fr_of hp hS (o := 6560) (by omega) (by omega) hq

/-- **What the inner closure finds.** -/
theorem stage_pre (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {d : MachineData} (hK : Keep (cx A S m) d) (hk : Kept m.dmem d.dmem) (hrsp : rspOf d = gA A m 17)
    (rdi : reg d .rdi = (stg A m h s).out) (rsi : reg d .rsi = (stg A m h s).env) (rdx : reg d .rdx = (stg A m h s).fo) (rcx : reg d .rcx = BitVec.ofNat 64 (cnt A s))
    (r8 : reg d .r8 = (stg A m h s).bo) (r9 : reg d .r9 = BitVec.ofNat 64 (cnt A s))
    (hw : ∀ p ∈ [(8, A.s + 512 * s), (16, A.s + 512 * s + 2 * cnt A s), (280, A.fp.toNat), (288, A.N), (296, A.rp.toNat), (304, A.bp.toNat), (312, A.N)],
      WordAt d.dmem (gA A m 17 + BitVec.ofNat 64 p.1) 8 p.2) :
    StagePre (stg A m h s) F G r d ∧ (∀ q, (stg A m h s).Rd d q → (cx A S m).Rd q) ∧ ∀ q, (stg A m h s).Wr d q → (cx A S m).Wr q := by
  have hg := good hp hS
  have hS' : 13672 ≤ S := hS
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨c1, c2, c3, -⟩ := cnt_le hs
  have hn := nums hp
  have off8 : ∀ a : Nat, gA A m 17 + BitVec.ofNat 64 280 + BitVec.ofNat 64 a = gA A m 17 + BitVec.ofNat 64 (280 + a) := fun a ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have rd : ∀ q, A.R m q → d.dmem.get? q = m.dmem.get? q := fun q hq ↦ hK.read hg hq
  have Rr : ∀ q, A.R m q → ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) := fun q hq hn ↦ hp.readOff q hq ((hg.scrR q).2 hn)
  have sr : ∀ q, scratchRet d 920 q ↔ (gA A m 17).toNat - 920 ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + 8 := fun q ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp]
  have inS : ∀ q, ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) → scratchRet m S q := fun q hq ↦ (hg.scrR q).2 hq
  -- where an output is
  have hfo : ∀ q, InRange (stg A m h s).fo (24 * cnt A s) q → if h then Fr A m 416 6560 q else ∃ i < 24 * cnt A s, q = D A false s + BitVec.ofNat 64 i := fun q hq ↦ by
    have := out_at (h := h) hp hS hs false hq
    cases h
    · exact this
    · have := this; simp only [ite_true, Fr, bufO] at this ⊢; simp only [Bool.false_eq_true, ite_false] at this; omega
  have hbo : ∀ q, InRange (stg A m h s).bo (24 * cnt A s) q → if h then Fr A m 6560 12704 q else ∃ i < 24 * cnt A s, q = D A true s + BitVec.ofNat 64 i := fun q hq ↦ by
    have := out_at (h := h) hp hS hs true hq
    cases h
    · exact this
    · have := this; simp only [ite_true, Fr, bufO] at this ⊢; omega
  have hou : ∀ q, InRange (stg A m h s).out 96 q → Fr A m 320 416 q := fun q hq ↦ fr_of hp hS (by decide) (by decide) hq
  have hO : ∀ q, (stg A m h s).O q → Fr A m 320 12704 q ∨ A.O q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · have := hfo q hq
      cases h
      · obtain ⟨i, hi, rfl⟩ := this; exact .inr ((Ds hp hs false).2.2.2.2 i hi)
      · simp only [ite_true] at this; exact .inl (by unfold Fr at this ⊢; omega)
    · have := hbo q hq
      cases h
      · obtain ⟨i, hi, rfl⟩ := this; exact .inr ((Ds hp hs true).2.2.2.2 i hi)
      · simp only [ite_true] at this; exact .inl (by unfold Fr at this ⊢; omega)
    · exact .inl (by have := hou q hq; unfold Fr at this ⊢; omega)
  have hR : ∀ q, (stg A m h s).R d q → Fr A m 8 24 q ∨ Fr A m 280 320 q ∨ A.R m q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inr (.inl (fr_of hp hS (o := 280) (n := 40) (by decide) (by decide) hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
    · rw [hrsp] at hq
      exact .inl (fr_of hp hS (o := 8) (n := 16) (by decide) (by decide) hq)
  have map : ∀ q, scratchRet m S q → (d.dmem.get? q).isSome := fun q hq ↦ hk _ (LocalJob.mapped_at hp.stack.2.2 hq)
  have fo_nw : NoWrap (stg A m h s).fo (24 * cnt A s) := by
    unfold NoWrap
    cases h
    · exact (Ds hp hs false).2.2.1
    · show (gA A m 17 + BitVec.ofNat 64 416).toNat + _ ≤ _; rw [p4 _ (by decide)]; omega
  have bo_nw : NoWrap (stg A m h s).bo (24 * cnt A s) := by
    unfold NoWrap
    cases h
    · exact (Ds hp hs true).2.2.1
    · show (gA A m 17 + BitVec.ofNat 64 6560).toNat + _ ≤ _; rw [p4 _ (by decide)]; omega
  have w := fun p hp ↦ hw p hp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hw
  have stk' : Mapped d.dmem (rspOf d - BitVec.ofNat 64 920) (920 + 8) := fun i hi ↦ by
    have h1 : scratchRet d 920 (rspOf d - BitVec.ofNat 64 920 + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
    rw [sr] at h1
    exact map _ (inS _ (by omega))
  refine ⟨{ rdi, rsi, rdx, rcx, r8, r9
            start := by rw [hrsp]; exact w1
            stop := by rw [hrsp]; exact w2
            le := by show A.s + 512 * s + 2 * cnt A s ≤ A.N; omega
            pos := c2
            env := ⟨w3, by show WordAt _ (gA A m 17 + BitVec.ofNat 64 280 + BitVec.ofNat 64 8) _ _; rw [off8]; exact w4,
              by show WordAt _ (gA A m 17 + BitVec.ofNat 64 280 + BitVec.ofNat 64 16) _ _; rw [off8]; exact w5,
              by show WordAt _ (gA A m 17 + BitVec.ofNat 64 280 + BitVec.ofNat 64 24) _ _; rw [off8]; exact w6,
              by show WordAt _ (gA A m 17 + BitVec.ofNat 64 280 + BitVec.ofNat 64 32) _ _; rw [off8]; exact w7⟩
            scalar := fun l hl ↦ (hp.scalar l hl).of_agree fun i hi ↦ rd _ (.inr (.inl (by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_of hp.noWrap.2.1 (by omega))))
            f := fun j hj i hi ↦ (rd _ (.inr (.inr (.inr (.inl (in_of hp.noWrap.2.2.2.1 (show 24 * j + i < 24 * A.N by have : j < A.N := hj; omega))))))).trans (hp.f j hj i hi)
            b := fun j hj i hi ↦ (rd _ (.inr (.inr (.inr (.inr (.inl (in_of hp.noWrap.2.2.2.2.1 (show 24 * j + i < 24 * A.N by have : j < A.N := hj; omega)))))))).trans (hp.b j hj i hi)
            consts := ?_
            noWrap := ⟨by unfold NoWrap; show (gA A m 17 + BitVec.ofNat 64 280).toNat + _ ≤ _; rw [p4 _ (by decide)]; omega, hp.noWrap.2.1, hp.noWrap.2.2.2.1, hp.noWrap.2.2.2.2.1,
              by unfold NoWrap; rw [hrsp]; omega⟩
            noWrapO := ⟨fo_nw, bo_nw, by unfold NoWrap; show (gA A m 17 + BitVec.ofNat 64 320).toNat + _ ≤ _; rw [p4 _ (by decide)]; omega⟩
            mapped := fun q hq ↦ (hO q hq).elim (fun hq ↦ map q (inS q (by unfold Fr at hq; omega))) fun hq ↦ hk _ (hp.mapped q hq)
            stack := ⟨by rw [hrsp]; show 920 ≤ _; omega, by rw [hrsp]; omega, stk'⟩
            rule := .of (by rw [hrsp]; have := hp.rule.align; omega) hK.1
            apart := fun q ↦ ⟨fun h1 ↦ ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩, fun h1 h2 ↦ ?_⟩
            offR := fun q hq ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
            readOff := fun q hq h1 ↦ ?_ }, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hc := hp.consts
    refine ⟨fun i hi ↦ (hc.tab4 i hi).of_agree fun u hu ↦ rd _ ?_, fun i hi ↦ (hc.tab2 i hi).of_agree fun u hu ↦ rd _ ?_, hc.one.of_agree fun u hu ↦ rd _ ?_, hc.align, hc.noWrap⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inl (in_of hc.noWrap.1 (by omega))))))))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl (in_of hc.noWrap.2.1 (by omega)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (in_of hc.noWrap.2.2 hu))))))))
  · have a1 := hfo q h1
    have a2 := hbo q h2
    cases h
    · obtain ⟨i, hi, e1⟩ := a1
      obtain ⟨j, hj, e2⟩ := a2
      rw [D_at] at e1 e2
      exact obs_ne hp (h := false) (h' := true) (by decide) (by omega) (by omega) (e1.symm.trans e2)
    · simp only [ite_true, Fr] at a1 a2; omega
  · have a1 := hfo q h1
    have a2 := hou q h2
    unfold Fr at a2
    cases h
    · obtain ⟨i, hi, rfl⟩ := a1
      exact p5 _ ((Ds hp hs false).2.2.2.2 i hi) (by omega)
    · simp only [ite_true, Fr] at a1; omega
  · have a1 := hbo q h1
    have a2 := hou q h2
    unfold Fr at a2
    cases h
    · obtain ⟨i, hi, rfl⟩ := a1
      exact p5 _ ((Ds hp hs true).2.2.2.2 i hi) (by omega)
    · simp only [ite_true, Fr] at a1; omega
  · rcases hO q hq with a | a <;> rcases hR q h1 with b | b | b
    · unfold Fr at a b; omega
    · unfold Fr at a b; omega
    · exact Rr q b (by unfold Fr at a; omega)
    · exact p5 q a (by unfold Fr at b; omega)
    · exact p5 q a (by unfold Fr at b; omega)
    · exact (hp.offR q a).1 b
  · rw [sr] at h1
    rcases hO q hq with a | a
    · unfold Fr at a; omega
    · exact p5 q a (by omega)
  · rw [sr] at h1
    rcases hR q hq with b | b | b
    · unfold Fr at b; omega
    · unfold Fr at b; omega
    · exact Rr q b (by omega)
  · rcases hq with hq | hq | hq
    · exact (hR q hq).elim (fun b ↦ .inr (.inr (inS q (by unfold Fr at b; omega)))) fun b ↦ b.elim (fun b ↦ .inr (.inr (inS q (by unfold Fr at b; omega)))) .inl
    · exact (hO q hq).elim (fun b ↦ .inr (.inr (inS q (by unfold Fr at b; omega)))) fun b ↦ .inr (.inl b)
    · rw [sr] at hq; exact .inr (.inr (inS q (by omega)))
  · rcases hq with hq | hq
    · exact (hO q hq).elim (fun b ↦ .inr (inS q (by unfold Fr at b; omega))) .inl
    · rw [sr] at hq; exact .inr (inS q (by omega))

/-! ## `memcpy` -/

/-- **A copy of `len` bytes** of stage `s` from byte `x` on. -/
theorem copyM (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {C : X64.Conf} (hSm : Sm + 12736 ≤ S) (hRd : ∀ q, (cx A S m).Rd q → C.Rd q) (hWr : ∀ q, (cx A S m).Wr q → C.Wr q)
    {x len : Nat} {d : MachineData} (hK : Keep (cx A S m) d) (hk : Kept m.dmem d.dmem) (hM : Mem A F G r m s (oo (24 * cnt A s) h x) true d.dmem) (hrsp : rspOf d = gA A m 17 + BitVec.ofNat 64 16)
    (rdi : reg d .rdi = D A h s + BitVec.ofNat 64 x) (rsi : reg d .rsi = gA A m 17 + BitVec.ofNat 64 (bufO h + x)) (rdx : (reg d .rdx).toNat = len) (hx : x + len ≤ 24 * cnt A s) :
    (MemcpyPre d ∧ StackOk d Sm ∧ CallRule d ∧ (∀ q, InRange (reg d .rsi) (reg d .rdx).toNat q ∨ scratchRet d Sm q → C.Rd q) ∧
      ∀ q, InRange (reg d .rdi) (reg d .rdx).toNat q ∨ scratchRet d Sm q → C.Wr q) ∧
    ∀ d2, (UpToScratch Sm MemcpyPost d d2 ∧ d2.df = false) → SameOutside d.dmem d2.dmem (May A S m s (oo (24 * cnt A s) h x) 16) ∧ Saved d d2 ∧ Keep (cx A S m) d2 ∧
      Mem A F G r m s (oo (24 * cnt A s) h (x + len)) true d2.dmem := by
  have hg := good hp hS
  have hS' : 13672 ≤ S := hS
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨c1, c2, c3, -⟩ := cnt_le hs
  obtain ⟨d1, d2', d3, d4, d5⟩ := Ds hp hs h
  have hb : 416 ≤ bufO h ∧ bufO h + 6144 ≤ 12704 := by cases h <;> decide
  have er : (rspOf d).toNat = (gA A m 17).toNat + 16 := by rw [hrsp, p4 _ (by decide)]
  have es := p4 (bufO h + x) (by omega)
  have sr : ∀ q, scratchRet d Sm q ↔ (gA A m 17).toNat + 16 - Sm ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + 24 := fun q ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [er]; omega) (by rw [er]; omega), er]
  have inS : ∀ q, ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) → scratchRet m S q := fun q hq ↦ (hg.scrR q).2 hq
  have map : ∀ q, scratchRet m S q → (d.dmem.get? q).isSome := fun q hq ↦ hk _ (LocalJob.mapped_at hp.stack.2.2 hq)
  have srS : ∀ q, scratchRet d Sm q → scratchRet m S q := fun q hq ↦ inS q (by rw [sr] at hq; omega)
  -- the bytes of the two strings
  have hdst : ∀ i < len, (D A h s + BitVec.ofNat 64 x + BitVec.ofNat 64 i).toNat = (D A h s).toNat + (x + i) ∧ A.O (D A h s + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ⟨d4 _ (by omega), d5 _ (by omega)⟩
  have hsrc : ∀ i < len, (gA A m 17 + BitVec.ofNat 64 (bufO h + x) + BitVec.ofNat 64 i).toNat = (gA A m 17).toNat + (bufO h + x + i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact p4 _ (by omega)
  have ofR : ∀ {a : BitVec 64} {q : BitVec 64}, InRange a len q → ∃ i < len, q = a + BitVec.ofNat 64 i := fun {a q} hq ↦ ⟨_, hq, (BarFix.at_off _ _).symm⟩
  -- the stage's place is off the stack
  have clr : (D A h s).toNat + 24 * cnt A s ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ (D A h s).toNat := by
    by_contra hn
    have hn := not_or.1 hn
    have e := d4 (max (D A h s).toNat ((rspOf m).toNat - S) - (D A h s).toNat) (by omega)
    exact p5 _ (d5 (max (D A h s).toNat ((rspOf m).toNat - S) - (D A h s).toNat) (by omega)) (by rw [e]; omega)
  have dx : (D A h s + BitVec.ofNat 64 x).toNat = (D A h s).toNat + x ∨ (len = 0 ∧ (D A h s + BitVec.ofNat 64 x).toNat = 0) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have stk : StackOk d Sm := ⟨by rw [er]; omega, by rw [er]; omega, fun i hi ↦ map _ (srS _ (inRange_ofNat hi (by omega)))⟩
  refine ⟨⟨⟨⟨Nat.zero_le _, stk.2.1, fun i hi ↦ map _ (inS _ ?_)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, stk, .of (by rw [er]; have := hp.rule.align; omega) hK.1, fun q hq ↦ hRd q ?_, fun q hq ↦ hWr q ?_⟩,
    fun e2 ⟨⟨⟨dm, ⟨_, hby, hso, hsv⟩, hsc⟩, hkp⟩, hdf⟩ ↦ ?_⟩
  · have e : rspOf d - BitVec.ofNat 64 0 + BitVec.ofNat 64 i = gA A m 17 + BitVec.ofNat 64 (16 + i) := by
      rw [show rspOf d - BitVec.ofNat 64 0 = rspOf d from BitVec.sub_zero _, hrsp, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, p4 _ (by omega)]
    omega
  · rw [rdi, rdx]; exact fun i hi ↦ hk _ (hp.mapped _ (hdst i hi).2)
  · rw [rsi, rdx]; exact fun i hi ↦ map _ (inS _ (by rw [hsrc i hi]; omega))
  · rw [rdi, rdx]; unfold NoWrap; omega
  · rw [rsi, rdx]; unfold NoWrap; rw [es]; omega
  · rw [rdi, rdx, rsi]; unfold Apart; rw [es]; omega
  · rw [rdi, rdx]; unfold Apart; rw [er]; omega
  · rcases hq with hq | hq
    · rw [rsi, rdx] at hq
      obtain ⟨i, hi, rfl⟩ := ofR hq
      exact .inr (.inr (inS _ (by rw [hsrc i hi]; omega)))
    · exact .inr (.inr (srS q hq))
  · rcases hq with hq | hq
    · rw [rdi, rdx] at hq
      obtain ⟨i, hi, rfl⟩ := ofR hq
      exact .inl (hdst i hi).2
    · exact .inr (srS q hq)
  · rw [rdi, rdx] at hso hby
    rw [rsi] at hby
    have sc : ∀ q, scratch d Sm q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + 16 := fun q hq ↦ by
      rw [KeccakGkr.scratch_iff (by rw [er]; omega), er] at hq; omega
    have oh : oo (24 * cnt A s) h x h = x := ite_eq_left rfl
    have same : SameOutside d.dmem e2.dmem (May A S m s (oo (24 * cnt A s) h x) 16) := fun q hn ↦ by
      refine (hsc q fun hq ↦ hn (.inl (sc q hq))).trans (hso q fun hq ↦ hn (.inr ?_))
      obtain ⟨i, hi, rfl⟩ := ofR hq
      exact ⟨h, x + i, by rw [oh]; omega, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    have hoo : ∀ h', oo (24 * cnt A s) h x h' ≤ 24 * cnt A s := fun h' ↦ by
      unfold oo
      split
      · omega
      · split <;> omega
    refine ⟨same, ⟨hsv.1, hkp⟩, keep_step hp hS hs hK same (by decide) hdf, hM.step hp hS hs same (by decide) hoo (fun h' i h1 h2 ↦ ?_)
      fun _ ↦ .inl ⟨rfl, by decide⟩⟩
    by_cases e : h' = h
    · subst e
      rw [oh] at h1
      have h2 : i < x + len := by rwa [oo, ite_eq_left rfl] at h2
      have e1 : D A h' s + BitVec.ofNat 64 i = D A h' s + BitVec.ofNat 64 x + BitVec.ofNat 64 (i - x) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, show x + (i - x) = i by omega]
      rw [hsc _ fun hq ↦ p5 _ (d5 i (by omega)) (by have := sc _ hq; omega), e1]
      have h3 := hby (i - x) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
      refine h3.trans ?_
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      have h4 := hM.bufs rfl h' (i / 24) (show i / 24 < cnt A s by omega) (i % 24) (Nat.mod_lt _ (by decide))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h4
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bufO h' + x + (i - x) = bufO h' + i by omega, h4]
      rfl
    · unfold oo at h1 h2
      rw [ite_eq_right e] at h1 h2
      omega

/-- **A call of `memcpy`**, from a walk's leaf to the cut at its return. -/
theorem callC (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {C : X64.Conf} (hmc : X64.MemcpyR C Sm) (hSm : Sm + 12736 ≤ S) (hRd : ∀ q, (cx A S m).Rd q → C.Rd q)
    (hWr : ∀ q, (cx A S m).Wr q → C.Wr q) {x len : Nat} {A' B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 12752 (cx A S m).Out noH A' P g st) (hR : Regs (cx A S m) A' g) (hlow : ∀ j < 55, g j = gA A m j) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data)
    (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call "memcpy" B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A' B 5 T lim dirtyM [] = true)
    (hcov : (A'.dirty ++ lim ++ dirtyM).all (covered σ (exOf [] []) A' B) = true) (hb : A'.born = []) (hC : B.rs = rsB ∧ B.aliases = argA ∧ B.bounds = [])
    (hσ : σ.all (fun p ↦ decide (55 ≤ p.1)) = true) (hK : Keep (cx A S m) st1.data) (hM : Mem A F G r m s (oo (24 * cnt A s) h x) true st1.data.dmem) (hrsp : T.reg .rsp = some (.ptr 0 16))
    (rdi : reg st1.data .rdi = D A h s + BitVec.ofNat 64 x) (rsi : reg st1.data .rsi = gA A m 17 + BitVec.ofNat 64 (bufO h + x)) (rdx : (reg st1.data .rdx).toNat = len)
    (hx : x + len ≤ 24 * cnt A s) (hP' : ∀ d2, Keep (cx A S m) d2 → Mem A F G r m s (oo (24 * cnt A s) h (x + len)) true d2.dmem →
      (∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A m j) → P' (gOf σ (A'.envAt k g st.data)) d2) : Eventually C.tr (AtT k (cx A S m) B P') st1 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨h1, h2⟩ := copyM hp hS hs hSm hRd hWr hK (hA.kept.trans (hm.kept_ro hA.wf)) hM ((hm.regs _ _ hrsp).trans (ptr0 hR hlow 16)) rdi rsi rdx hx
  have low : ∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A m j := fun j hj ↦ (gOf_low hσ hj).trans (hlow j hj)
  refine callX hA hm hpc hmc h1 hok hcov hb hC (fun _ ↦ low) fun st2 hq ↦ ?_
  obtain ⟨q1, q2, q3, q4⟩ := h2 st2.data hq
  refine ⟨q1.mono fun q hq ↦ ?_, q2, hP' _ q3 q4 low⟩
  rcases hq with hq | ⟨h', i, -, hi, rfl⟩
  · by_cases hb : (gA A m 17).toNat ≤ q.toNat
    · exact .inl ((lim0 hR hlow).2 ⟨hb, hq.2⟩)
    · exact .inr (.inr ⟨hq.1, by show q.toNat + 12752 < (rspOf m).toNat; omega⟩)
  · exact .inr (.inl ((Ds hp hs h').2.2.2.2 i hi))

/-- **The inner closure** on stage `s`. -/
theorem sC (hc : Placed FoldAndMsgLsbClosure0.code k) (hkb : Placed Closure0Closure02.code kb) (hka : Placed WhirAdjacentDots.code ka) (hp : TaskPre A F G r S m) (hS : taskStack ≤ S)
    (hl : Lift tr (cx A S m).Rd (cx A S m).Wr) {st : MachineState} (hA : AtT k (cx A S m) (cC h) (PC A F G r S m h s) st) : Eventually tr (AtT k (cx A S m) (cR h) (PR A F G r S m h s)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hs := hP.at'.lt
  have hS' : 13672 ≤ S := hS
  have hn := nums hp
  have hg := good hp hS
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨c1, c2, c3, -⟩ := cnt_le hs
  have hR := regs1 hp hP.low (C := cC h) (by cases h <;> decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn hg hA.fixed) (rC h) ⟨by cases h <;> rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := regsC_ok h
  have hw : writesWithin (SC h) dirtyR = true := by
    have := cCR h
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hs1 : SameOutside st.data.dmem st1.data.dmem (Fr A m 0 24) := (hm.sameOutside_within hA.wf hw).mono fun q hq ↦ (lim0 hR hP.low).1 hq
  have hK1 : Keep (cx A S m) st1.data := keep_step (o := fun _ ↦ 0) (L := 24) hp hS hs hP.keep (hs1.mono fun q hq ↦ .inl ⟨by unfold Fr at hq; omega, hq.2⟩) (by decide) (hm.df.trans hP.keep.1)
  have hM1 : Mem A F G r m s (fun _ ↦ 0) false st1.data.dmem :=
    hP.mem.step hp hS hs (L := 24) (hs1.mono fun q hq ↦ .inl ⟨by unfold Fr at hq; omega, hq.2⟩) (by decide) (fun _ ↦ Nat.zero_le _) (fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)) fun h ↦ by cases h
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e : ∀ {j : Nat} {v : BitVec 64}, g j = v → (Sym.var j).eval ((cC h).envAt k g st.data) = v := fun h ↦ h
  have hbase : ((cC h).envAt k g st.data).base 0 = gA A m 17 := by
    have h0 : ((cC h).regions g)[0]? = some (g 17, 12760) := by rw [Cut.regions_get, hR.fr]; rfl
    rw [Env.base_eq h0, hP.low 17 (by decide)]
  have wd : ∀ w ∈ (cC h).words.take 2 ++ keepW.drop 6, w.r = 0 → w.n = 8 → ∀ v : Nat, (w.v.eval ((cC h).envAt k g st.data)).toNat = v → WordAt st1.data.dmem (gA A m 17 + BitVec.ofNat 64 w.off) 8 v :=
    fun w hw h0 h8 v hv ↦ by
      obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := (cC h).toCut) (d' := st.data) (ret' := (Host.addrOf (k + (cC h).ret)).toBitVec) (fun _ _ ↦ rfl) hm (List.all_eq_true.mp (argW_ok h) w hw)
      have hb' : b = gA A m 17 := by rw [← hb, h0]; exact hbase
      rw [← hv]
      refine wordAt_of_bytes fun o ho ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hb']
      exact hby o (by omega)
  have nn : ∀ {y : Nat}, y < 2 ^ 64 → (BitVec.ofNat 64 y).toNat = y := fun hy ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hy
  have mem2 : (cC h).words.take 2 = [⟨0, 8, 8, .var 59⟩, ⟨0, 16, 8, .var 56⟩] := by cases h <;> rfl
  have lw : ∀ {j : Nat}, 30 ≤ j → j < 55 → g j = ((cst A m).lookup j).getD 0 := fun h1 h2 ↦ (hP.low _ h2).trans (ite_eq_right (by omega))
  have words : ∀ p ∈ [(8, A.s + 512 * s), (16, A.s + 512 * s + 2 * cnt A s), (280, A.fp.toNat), (288, A.N), (296, A.rp.toNat), (304, A.bp.toNat), (312, A.N)],
      WordAt st1.data.dmem (gA A m 17 + BitVec.ofNat 64 p.1) 8 p.2 := by
    have mk : ∀ (o : Nat) (s : Sym) (v : Nat), (⟨0, o, 8, s⟩ : Write) ∈ (cC h).words.take 2 ++ keepW.drop 6 → (s.eval ((cC h).envAt k g st.data)).toNat = v →
        WordAt st1.data.dmem (gA A m 17 + BitVec.ofNat 64 o) 8 v := fun o s v h1 h2 ↦ wd _ h1 rfl rfl v h2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [mem2] at mk
    refine ⟨mk 8 (.var 59) _ (by simp) ((congrArg _ hP.g59).trans (nn (by omega))), mk 16 (.var 56) _ (by simp) ((congrArg _ hP.g56).trans (nn (by omega))),
      mk 280 (.var 30) _ (by simp [keepW]) (congrArg _ (lw (by decide) (by decide))), mk 288 (.var 32) _ (by simp [keepW]) ((congrArg _ (lw (by decide) (by decide))).trans (nn (by omega))),
      mk 296 (.var 33) _ (by simp [keepW]) (congrArg _ (lw (by decide) (by decide))), mk 304 (.var 31) _ (by simp [keepW]) (congrArg _ (lw (by decide) (by decide))),
      mk 312 (.var 32) _ (by simp [keepW]) ((congrArg _ (lw (by decide) (by decide))).trans (nn (by omega)))⟩
  obtain ⟨pre, prd, pwr⟩ := stage_pre (h := h) hp hS hs hK1 hk1 ((hm.regs _ _ r1).trans ((ptr0 hR hP.low 0).trans (BitVec.add_zero _))) ((hm.regs _ _ r2).trans (ptr0 hR hP.low 320))
    ((hm.regs _ _ r3).trans (ptr0 hR hP.low 280)) (by
      refine (hm.regs _ _ r6).trans ?_
      cases h
      · exact (hP.plain rfl).1
      · exact ptr0 hR hP.low 416) ((hm.regs _ _ r4).trans hP.g73) (by
      refine (hm.regs _ _ r7).trans ?_
      cases h
      · exact (hP.plain rfl).2
      · exact ptr0 hR hP.low 6560) ((hm.regs _ _ r5).trans hP.g73) words
  have hlab : Kraken.label! stageSym = Host.addrOf kb := hkb.label (show Closure0Closure02.code[0]? = some (.label stageSym) by decide +kernel)
  have hspec : SpecR tr (Kraken.label! stageSym) (fun d ↦ d = st1.data) (StagePost (stg A m h s) F G r) := by
    rintro d rfl
    rw [hlab]
    exact Stage.stageRun hka kb hkb tr _ F G r _ pre fun t P hs ↦ hl t P (hs.mono prd pwr)
  have hgk : ∀ (d2 : MachineData) (j : Nat), j < 120 → gC [] [] resW ((cC h).envAt k g st.data) d2 j = g j := fun d2 j hj ↦
    (gC_gok [] [] resW _ d2 j (by
      simp only [exOf, resW, List.map_nil, List.nil_append, List.map_map, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      omega)).trans rfl
  refine callX hA hm hpc hspec rfl (cCR h) (cov.1 h) (by cases h <;> rfl) ⟨by cases h <;> rfl, by cases h <;> rfl, by cases h <;> rfl⟩ (fun d2 j hj ↦ (hgk d2 j (by omega)).trans (hP.low j hj))
    fun st2 hq ↦ ?_
  have er : rspOf st1.data = gA A m 17 := (hm.regs _ _ r1).trans ((ptr0 hR hP.low 0).trans (BitVec.add_zero _))
  have sc : ∀ q, scratch st1.data 920 q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [er]; omega), er] at hq; omega
  have hou : ∀ q, InRange (stg A m h s).out 96 q → Fr A m 320 416 q := fun q hq ↦ fr_of hp hS (by decide) (by decide) hq
  have hin : ∀ t : Bool, ∀ q, InRange (if t then (stg A m h s).bo else (stg A m h s).fo) (24 * cnt A s) q →
      (h = true ∧ Fr A m 416 12704 q) ∨ (h = false ∧ ∃ i < 24 * cnt A s, q = D A t s + BitVec.ofNat 64 i) := fun t q hq ↦ by
    have := out_at (h := h) hp hS hs t hq
    cases h
    · exact .inr ⟨rfl, this⟩
    · simp only [ite_true] at this
      exact .inl ⟨rfl, by cases t <;> (unfold Fr at this ⊢; simp only [bufO, Bool.false_eq_true, ite_false, ite_true] at this; omega)⟩
  have cls : ∀ q, (stg A m h s).O q ∨ scratch st1.data stageStack q → ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + 416 ∧ (q.toNat < (gA A m 17).toNat ∨ Fr A m 320 416 q)) ∨
      (h = true ∧ Fr A m 416 12704 q) ∨ (h = false ∧ ∃ t, ∃ i < 24 * cnt A s, q = D A t s + BitVec.ofNat 64 i) := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inr ((hin false q hq).imp id fun h ↦ ⟨h.1, _, h.2⟩)
    · exact .inr ((hin true q hq).imp id fun h ↦ ⟨h.1, _, h.2⟩)
    · have := hou q hq; exact .inl ⟨by unfold Fr at this; omega, by unfold Fr at this; omega, .inr this⟩
    · have := sc q hq; exact .inl ⟨this.1, by omega, .inl this.2⟩
  have same : SameOutside st1.data.dmem st2.data.dmem (May A S m s (fun _ ↦ 0) (if h then 12704 else 416)) := hq.same.mono fun q hq ↦ by
    rcases cls q hq with h1 | ⟨e, h1⟩ | ⟨e, t, i, hi, e1⟩
    · exact .inl ⟨h1.1, by split <;> omega⟩
    · subst e; exact .inl ⟨by unfold Fr at h1; omega, h1.2⟩
    · exact .inr ⟨t, i, Nat.zero_le _, hi, e1⟩
  refine ⟨hq.same.mono fun q hq ↦ ?_, hq.saved, ?_⟩
  · have lm : ∀ hi, (0, 320, hi) ∈ outL h → Fr A m 320 hi q → InLim ((cC h).envAt k g st.data) (outL h) q := fun hi h1 h2 ↦ by
      have := (lim0 (k := k) (d := st.data) hR hP.low).2 h2
      obtain ⟨p, hp, rest⟩ := this
      rw [List.mem_singleton.mp hp] at rest
      exact ⟨_, h1, rest⟩
    rcases cls q hq with ⟨h1, -, h2 | h2⟩ | ⟨e, h1⟩ | ⟨e, t, i, hi, e1⟩
    · exact .inr (.inr ⟨h1, by show q.toNat + 12752 < (rspOf m).toNat; omega⟩)
    · refine .inl (lm (if h then 12704 else 416) (List.mem_singleton_self _) ⟨h2.1, ?_⟩)
      have := h2.2; split <;> omega
    · subst e; exact .inl (lm 12704 (List.mem_singleton_self _) ⟨by have := h1.1; omega, h1.2⟩)
    · rw [e1]; exact .inr (.inl ((Ds hp hs t).2.2.2.2 i hi))
  have hL : (if h then 12704 else 416) ≤ 12752 := by split <;> decide
  have part : ∀ t : Bool, F192sAt st2.data.dmem (if t then (stg A m h s).bo else (stg A m h s).fo) (cnt A s) fun i ↦ FD A F G r t (256 * s + i) := fun t ↦ by
    cases t
    · refine fun j hj i hi ↦ (hq.fo j hj i hi).trans ?_
      show some (f192Byte (foldF F r (A.s + 512 * s) j) i) = _
      rw [foldF_stage]; rfl
    · refine fun j hj i hi ↦ (hq.bo j hj i hi).trans ?_
      show some (f192Byte (foldF G r (A.s + 512 * s) j) i) = _
      rw [foldF_stage]; rfl
  refine ⟨⟨keep_step hp hS hs hK1 same hL hq.df, fun j hj ↦ (hgk _ j (by omega)).trans (hP.low j hj), ?_⟩, ?_, fun i hi ↦ (hgk _ _ (by omega)).trans (hP.acc i hi), fun i hi ↦ ?_,
    (hgk _ _ (by decide)).trans hP.g73, fun e ↦ ⟨(hgk _ _ (by decide)).trans (hP.fst e).g71, (hgk _ _ (by decide)).trans (hP.fst e).g72⟩⟩
  · refine hM1.step hp hS hs same hL (fun _ ↦ Nat.zero_le _) (fun t i _ hi ↦ ?_) fun e ↦ .inr fun t ↦ ?_
    · cases h
      · have hi : i < 24 * cnt A s := hi
        have := part t (i / 24) (by omega) (i % 24) (Nat.mod_lt _ (by decide))
        rw [Nat.div_add_mod] at this
        cases t <;> exact this
      · exact absurd hi (Nat.not_lt_zero _)
    · subst e
      have := part t
      cases t <;> exact this
  · have a := hP.at'
    exact ⟨a.lt, (hgk _ _ (by decide)).trans a.g60, (hgk _ _ (by decide)).trans a.g61, (hgk _ _ (by decide)).trans a.g62, (hgk _ _ (by decide)).trans a.g63, (hgk _ _ (by decide)).trans a.g64,
      (hgk _ _ (by decide)).trans a.g65, (hgk _ _ (by decide)).trans a.g66, (hgk _ _ (by decide)).trans a.g67, (hgk _ _ (by decide)).trans a.g68, (hgk _ _ (by decide)).trans a.g69,
      (hgk _ _ (by decide)).trans a.g70⟩
  · have e1 : gC [] [] resW ((cC h).envAt k g st.data) st2.data (120 + i) = NativeRustcX64.word st2.data.dmem (gA A m 17 + BitVec.ofNat 64 (320 + 8 * i)) := by
      have hf : resW.find? (fun q ↦ q.2.2 == 120 + i) = some (0, 320 + 8 * i, 120 + i) := by interval_cases i <;> rfl
      unfold gC
      rw [List.find?_nil, hf]
      show NativeRustcX64.word _ (((cC h).envAt k g st.data).base 0 + _) = _
      rw [hbase]
    have eV : dots (foldF F r (A.s + 512 * s)) (foldF G r (A.s + 512 * s)) (cnt A s / 2) = V A F G r s := by
      unfold V
      rw [show foldF F r (A.s + 512 * s) = fun i ↦ FD A F G r false (256 * s + i) from funext fun i ↦ foldF_stage _ _ _ _,
        show foldF G r (A.s + 512 * s) = fun i ↦ FD A F G r true (256 * s + i) from funext fun i ↦ foldF_stage _ _ _ _]
    rw [e1]
    refine byteOf_inj fun u hu ↦ ?_
    have hb : ∀ u < 8, st2.data.dmem.get? (gA A m 17 + BitVec.ofNat 64 (320 + 8 * i) + BitVec.ofNat 64 u) = some (Sym.byteOf (accW (V A F G r s) i) u) := fun u hu ↦ by
      have := hq.sums (8 * i + u) (by omega)
      rw [show (stg A m h s).s = A.s + 512 * s from rfl, show (stg A m h s).k = cnt A s from rfl, eV, sumsByte_eq _ (by omega), show (8 * i + u) / 8 = i by omega, show (8 * i + u) % 8 = u by omega,
        show (stg A m h s).out = gA A m 17 + BitVec.ofNat 64 320 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact this
    have := get?_of_word (d := st2.data.dmem) (fun u hu ↦ by rw [hb u hu]; rfl) hu
    rw [hb u hu] at this
    exact (Option.some.inj this).symm

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
