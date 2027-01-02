module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Mid
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
import ProverAsm.Heavy

/-!
# `skip_sums`' total, from the dispatch's end to the slots' free (x86-64)

`2689` to `2778`: the `65` sums of seven words allocated, the merge loop (`Merge.lean`), the slots' array freed.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
abbrev pyCuts : List Nat := [2700, 2713, 2772, 2778]

def pyA : SState := gS "calloc" [74480] [] [fr16] [] []
def pyC : SState := gS "free" [74480] [] [fr16] [] []

end

public section

sym_walk kpyA := run code jumpTargets pyCuts 2689 pyA
sym_walk kpyB := run code jumpTargets (pyCuts.erase 2700) 2700 suD
sym_walk kpyC := run code jumpTargets (pyCuts.erase 2772) 2772 pyC

/-- The end of the slots. -/
abbrev endS : Sym := .bin .add .W64 (.reg .r13) (.load 0 176 8)

@[expose] def okPayA (lf : Leaf) : Bool :=
  decide (lf.stop = .call "calloc" 2700) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .r12, .r13] lf.S && decide (lf.S.reg .rdi = some (.lit 3640)) && decide (lf.S.reg .rsi = some (.lit 1)) &&
    wroteAt 0 176 8 endS lf.S.mem && keepsBy 0 74480 [(0, 16), (176, 184), (11472, 11504)] lf.S.mem

@[expose] def okPayB (lf : Leaf) : Bool :=
  decide (lf.stop = .call hErr 10556) && decide ((zC .rax, true) ∈ lf.conds) && decide (lf.S.reg .rdi = some (.lit 8)) ||
    (decide (lf.stop = .at 2772) && decide ((zC .r12, true) ∈ lf.conds)) ||
    (decide (lf.stop = .at 2713) && decide ((zC .rax, false) ∈ lf.conds) && decide (lf.S.mem = []) &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && decide (lf.S.reg .r13 = some (.reg .rax)) &&
      decide (lf.S.reg .rbx = some (.load 0 176 8)) && decide (lf.S.reg .r14 = some (.load 0 208 8)) && keepR [.rbp] lf.S)

/-- The slots' capacity is zero. -/
abbrev capT : SBool := .cmp .eq .W64 (.load 0 112 8) (.lit 0)

@[expose] def okPC (lf : Leaf) : Bool :=
  decide ((capT, true) ∈ lf.conds) && decide (lf.stop = .at 2778) ||
    (decide (lf.stop = .call "free" 2778) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      keepR [.rbp, .r13] lf.S && decide (lf.S.reg .rdi = some (.load 0 208 8)) && keepsBy 0 74480 [(0, 16)] lf.S.mem)

theorem okPayA_run : ∃ lv, run code jumpTargets pyCuts 2689 pyA = some lv ∧ lv.all okPayA = true :=
  ⟨_, kpyA, by heavy_decide⟩
theorem okPayB_run : ∃ lv, run code jumpTargets (pyCuts.erase 2700) 2700 suD = some lv ∧ lv.all okPayB = true :=
  ⟨_, kpyB, by heavy_decide⟩
theorem okPC_run : ∃ lv, run code jumpTargets (pyCuts.erase 2772) 2772 pyC = some lv ∧ lv.all okPC = true :=
  ⟨_, kpyC, by heavy_decide⟩

/-- Zero bytes are zero words. -/
theorem wordAt_zero {d : DataMem} {Q : BitVec 64} {n o : Nat} (h : BytesAt d Q (List.replicate n 0)) (ho : o + 8 ≤ n) :
    WordAt d (Q + BitVec.ofNat 64 o) 8 0 := by
  have hb : ∀ i < 8, d.get? (Q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    rw [add_add_ofNat]
    have := h (o + i) (by rw [List.length_replicate]; omega)
    rwa [List.getElem_replicate] at this
  refine ⟨fun i hi ↦ by rw [hb i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun _ ↦ 0) fun i hi ↦ by rw [hb i (List.mem_range.mp hi)]; exact Nat.zero_mul _]
  decide

/-- The frame's ranges written from `2689` to `2778`. -/
abbrev pyDr : List (Nat × Nat) := [(0, 16), (48, 56), (80, 88), (176, 184), (11472, 11504)]

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {σ : RtState}

/-- **A block the phase holds**: live, off the caller's bytes and the stack. -/
@[expose] def Held (c : DispCtx) (X : BitVec 64 → Prop) (σ : RtState) (b : BitVec 64 × Nat) : Prop :=
  b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → ¬ X q ∧ ¬ skipK.Stk c q

/-- **The slots merged and freed** (`2689` to `2778`): from the caller's bytes, every slot `MSlot` and its blocks in
the runtime, the total `v` at a new block `Q`, in `r13`; or the total's allocation is refused. -/
theorem pay_run (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hca : CallocSpec c.rt Si) (hfree : FreeSpec c.rt Si)
    {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {p : BitVec 64} {T : Nat} (hT1 : 1 ≤ T) (hT64 : T < 2 ^ 57)
    {dr : List (Nat × Nat)} {m0 : MachineData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2689))
    (H0 : Hp c 16 X (mBlocks pl 0 T ++ [(p, 128 * T)]) dr m0 σ st.data)
    (hnd : (mBlocks pl 0 T ++ [(p, 128 * T)]).Nodup)
    (hs : ∀ j < T, MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j))
    (h112 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 112) 8 T)
    (h176 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 (128 * T))
    (h208 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 208) 8 p.toNat)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 T) (h13 : reg st.data .r13 = p) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2778) ∧ ∃ Q σ',
      LSt c 16 X pyDr st.data σ' st'.data ∧ Held c X σ' (Q, 3640) ∧
      QAt st'.data.dmem Q (mTotal pl tv 0 T fun _ _ ↦ 0#64) ∧ SameThreads σ σ' ∧
      (∀ x ∈ σ.live, x ∉ mBlocks pl 0 T ++ [(p, 128 * T)] → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x = (Q, 3640) ∨ x ∈ σ.live) ∧
      (∀ q, InRange Q 3640 q → ∀ x ∈ σ.live, ¬ InRange x.1 x.2 q) ∧ reg st'.data .r13 = Q)) st := by
  have H := H0.rebase
  have hpL : (p, 128 * T) ∈ mBlocks pl 0 T ++ [(p, 128 * T)] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨-, hpN, hp0, -⟩ := H.ls.live (H.live _ hpL)
  have hpN' : p.toNat + 128 * T ≤ 2 ^ 64 := hpN
  have hcG : "calloc" ∈ runtimeSyms := by decide
  have hfG : "free" ∈ runtimeSyms := by decide
  -- `2689`: the end of the slots, then `calloc`
  have hwfA := H.ls.wfG (rs := []) (ro := []) hcG (ret := (Host.addrOf (k + 2700)).toBitVec) (by simp) (by simp)
  have hmA : Match (LEnv st.data c ([] ++ [(gotAddr "calloc", 8)]) [1] (Host.addrOf (k + 2700)).toBitVec) pyA st.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl ⟨H.ls.rsp, trivial⟩ trivial
      trivial (H.ls.regGot hcG).2
  obtain ⟨lv, hw, hall⟩ := okPayA_run
  refine andReach (walk_cases hp hw hwfA (fun lf hlf ↦ ?_) hpc hmA fun lf hlf st1 h' ↦ .done _ fun q1 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okPayA, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okPayA, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hsi⟩, w176⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr1 := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨H1, o1⟩ := H.step hm1 hwfA rfl rfl rfl hwi hko (dr' := [(0, 16), (176, 184), (11472, 11504)]) (by simp)
    (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr)
  have hend : endS.eval (LEnv st.data c ([] ++ [(gotAddr "calloc", 8)]) [1] (Host.addrOf (k + 2700)).toBitVec) =
      p + BitVec.ofNat 64 (128 * T) := by
    have hadd : ∀ a b : BitVec 64, BinOp.apply .add .W64 a b = a + b := fun a b ↦ by
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
    show BinOp.apply .add .W64 (reg st.data .r13) (Env.load _ 0 176 8) = _
    rw [hadd, h13, eval_load (r := 0) h176]
  have h176a : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 176) 8 (p + BitVec.ofNat 64 (128 * T)).toNat := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write (r := 0) (o := 176) (n := 8) rfl (by decide)
      (wroteAt_get w176))
    exact (congrArg (fun x : BitVec 64 ↦ WordAt st1.data.dmem (c.base + BitVec.ofNat 64 176) 8 x.toNat) hend).mp this
  have hslot1 : ∀ j < T, MSlot st1.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j) := fun j hj ↦
    (hs j hj).keep H1 (sz := 128 * T) hpL (by omega) fun x hx ↦ List.mem_append_left _ (mBlocks_mem (Nat.zero_le _) (by omega) hx)
  refine andReach (H1.ls.rebase.calloc hSi hca hpc1.1 (n := 3640) (by
      rw [show reg st1.data .rdi = 3640#64 from hm1.regs .rdi _ hdi, show reg st1.data .rsi = 1#64 from hm1.regs .rsi _ hsi]
      rfl) (by decide) fun st2 σ2 hpc2 hr2 L2r ht2 hres hcont2 ↦ .done _ fun q2 ↦ ?_)
  have L2 : LSt c 16 (XL X (mBlocks pl 0 T ++ [(p, 128 * T)])) [(0, 16), (176, 184), (11472, 11504)] st.data σ2 st2.data :=
    (H1.ls.trans L2r).mono_dr (by simp)
  have hstkL : ∀ x ∈ mBlocks pl 0 T ++ [(p, 128 * T)], ∀ q, InRange x.1 x.2 q → ¬ skipK.Stk c q := fun x hx q hq ↦
    H.ls.off q (.inr ⟨x, hx, hq⟩)
  have hslot2 : ∀ j < T, MSlot st2.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j) := fun j hj ↦ by
    have hsl := hs j hj
    have hbl : ∀ x ∈ ((pl j).map Place.blocks).getD [], x ∈ mBlocks pl 0 T ++ [(p, 128 * T)] := fun x hx ↦
      List.mem_append_left _ (mBlocks_mem (Nat.zero_le _) (by omega) hx)
    -- the kept bytes, relative to `st`
    have hk0 : ∀ q, XL X (mBlocks pl 0 T ++ [(p, 128 * T)]) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      (L2.keep q hq).1
    have hw : ∀ {b : BitVec 64 × Nat} (_ : b ∈ mBlocks pl 0 T ++ [(p, 128 * T)]) {o v : Nat}, o + 8 ≤ b.2 →
        WordAt st.data.dmem (b.1 + BitVec.ofNat 64 o) 8 v → WordAt st2.data.dmem (b.1 + BitVec.ofNat 64 o) 8 v :=
      fun {b} hb {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
        rw [add_add_ofNat]; exact hk0 _ (.inr ⟨b, hb, inRange_of_lt _ (by omega)⟩)
    cases hpl : pl j with
    | none =>
      rw [hpl] at hsl
      unfold MSlot at hsl ⊢
      rw [add_add_ofNat] at hsl ⊢
      exact hw hpL (show 128 * j + 8 + 8 ≤ 128 * T by omega) hsl
    | some q =>
      rw [hpl] at hsl hbl
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun n hn t ht ↦ ?_⟩
      · have := hsl.1 t ht
        rw [add_add_ofNat] at this ⊢
        exact hw hpL (show 128 * j + 8 * t + 8 ≤ 128 * T by omega) this
      · have := hsl.2.1 t ht
        rw [add_add_ofNat] at this ⊢
        exact hw (hbl (q.box, boxBytes) (by simp [Place.blocks])) (show 30016 + 8 * t + 8 ≤ 30112 by omega) this
      · exact hw (hbl (q.buf, totBytes) (by simp [Place.blocks])) (show 56 * n + 8 * t + 8 ≤ 3640 by omega) (hsl.2.2 n hn t ht)
  have hword2 : ∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 74480 → (o + 8 ≤ 176 ∨ 184 ≤ o) → (o + 8 ≤ 11472 ∨ 11504 ≤ o) →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v → WordAt st2.data.dmem (c.base + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 h3 h4 hw ↦ L2.word h2 (fun i hi ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl <;> simp only <;> omega) hw
  -- `2700`: null stops
  have hr2s : ∀ r ∈ [Reg64.r12, .r13], reg st2.data r = reg st.data r := fun r hr ↦
    (hr2 r ((by decide : ∀ r ∈ [Reg64.r12, .r13], calleeSaved r = true) r hr)).trans (kr1 r (List.mem_cons_of_mem _ hr))
  obtain ⟨hmB, hwfB⟩ := suD_match L2 (Host.addrOf (k + 10556)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okPayB_run
  refine andReach (walk_cases hp hw hwfB (fun lf hlf ↦ ?_) (hpc2.trans hpc1.2) hmB fun lf hlf st3 h' ↦ .done _ fun q3 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okPayB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · rw [h.1.1]; rfl
    · rw [h.1]; trivial
    · rw [h.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm3, hcs, hpc3⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okPayB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with (⟨⟨hs3, hc⟩, hdi3⟩ | ⟨-, hc⟩) | ⟨⟨⟨⟨⟨⟨⟨hs3, hc⟩, hme⟩, hsp3⟩, hr13⟩, hbx⟩, hr14⟩, hkr3⟩
  · rw [hs3] at hpc3
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true :=
      mem_of_allOf hcs hc
    have h0 : reg st2.data .rax = 0 := by rw [and64_self'] at h1; simpa [CmpOp.apply, NativeRustcX64.Sym.low] using h1
    exact .done _ (.inl (layer_lib (i := 2699) (l := "calloc@GOTPCREL") (by decide) rfl q1 hpc1.1 hpc1.2 q2 hpc2 (L2.rsp.trans (by rw [H1.ls.rsp, BitVec.add_assoc]; rfl)) h0 q3
      (.inl ⟨hpc3.1, by rw [show reg st3.data .rdi = 8#64 from hm3.regs .rdi _ hdi3]; decide, (hres.resolve_right fun h ↦ h.1 h0).2⟩)))
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .r12) (reg st2.data .r12)) (BitVec.ofNat 64 0) = true :=
      mem_of_allOf hcs hc
    rw [hr2s .r12 (by simp), h12, and64_self', ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide), decide_eq_true_eq] at h1
    omega
  rw [hs3] at hpc3
  have hax : reg st2.data .rax ≠ 0 := fun h0 ↦ by
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false :=
      mem_of_allOf hcs hc
    rw [h0] at h1
    exact absurd h1 (by decide)
  obtain ⟨-, hlv, hz, hQo⟩ := hres.resolve_left fun h ↦ hax h.1
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwfB hme
  have H3 : Hp c 16 X (mBlocks pl 0 T ++ [(p, 128 * T)]) [(0, 16), (176, 184), (11472, 11504)] st.data σ2 st3.data :=
    ⟨L2.same (r' := 16) (hm3.regs .rsp _ hsp3) (hm3.df.trans L2.df) ((hm3.regs .rbp _ (keepR_rbp hkr3)).trans rfl) hd3,
      fun x hx ↦ by rw [hlv]; exact List.mem_cons_of_mem _ (H.live x hx), H.offX⟩
  have h176c : WordAt st2.data.dmem (c.base + BitVec.ofNat 64 176) 8 (p + BitVec.ofNat 64 (128 * T)).toNat :=
    L2r.word (by decide) (fun i hi ab hab ↦ by rw [List.mem_singleton] at hab; subst hab; simp only; omega) h176a
  have hQl : (reg st2.data .rax, 3640) ∈ σ2.live := by rw [hlv]; exact List.mem_cons_self
  obtain ⟨f, hf⟩ : ∃ f, T = 0 + (f + 1) := ⟨T - 1, by omega⟩
  have hf' : f + 1 = T := by omega
  have hbx3 : reg st3.data .rbx = p + BitVec.ofNat 64 (128 * T) :=
    (hm3.regs .rbx _ hbx).trans (eval_load64 (r := 0) h176c)
  have h14' : reg st3.data .r14 = p + BitVec.ofNat 64 (128 * 0) := by
    rw [Nat.mul_zero, BitVec.add_zero]
    exact (hm3.regs .r14 _ hr14).trans (eval_load64 (r := 0) (hword2 (by decide) (by decide) (by decide) (by decide) h208))
  have loop := merge_loop (k := k) (c := c) (X := X) (pl := pl) (tv := tv) (Q := reg st2.data .rax) hp hSi hfree hpN f
    (i := 0) (v := fun _ _ ↦ 0#64) (σ := σ2) (m0 := st3.data) (st := st3) hf hpc3
  rw [hf'] at loop
  refine (loop ⟨H3.ls.rebase.mono_dr (by simp), H3.live, H3.offX⟩ hnd (fun j _ hj ↦ by rw [hd3]; exact hslot2 j hj)
    (by rw [hd3]; exact h176c) hQl (fun q hq ↦ ⟨(hQo q hq).1, (hQo q hq).2.1⟩) (fun n hn t ht ↦ ?_) hbx3
    (hm3.regs .r13 _ hr13) h14').bind fun st4 ⟨pc4, σ4, H4, q4, t4, l4, k4, r4⟩ ↦ ?_
  · rw [hd3]
    exact wordAt_zero hz (by omega)
  have hQn : (reg st2.data .rax, 3640) ∉ mBlocks pl 0 T ++ [(p, 128 * T)] := fun h ↦
    (hQo (reg st2.data .rax) (by unfold InRange; simp)).2.2 _ (H.live _ h) (by unfold InRange; simp)
  have hQ4 : (reg st2.data .rax, 3640) ∈ σ4.live := l4 _ hQl hQn
  have hw4 : ∀ {o v : Nat}, 16 ≤ o → o + 8 ≤ 74480 → (o + 8 ≤ 48 ∨ 56 ≤ o) → (o + 8 ≤ 80 ∨ 88 ≤ o) →
      (o + 8 ≤ 176 ∨ 184 ≤ o) → (o + 8 ≤ 11472 ∨ 11504 ≤ o) →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v → WordAt st4.data.dmem (c.base + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 h3 h4 h5 h6 hw ↦ H4.ls.word h2 (fun i hi ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl <;> simp only <;> omega) (by rw [hd3]; exact hword2 h1 h2 h5 h6 hw)
  have H34 : Hp c 16 X [(p, 128 * T)] pyDr st.data σ4 st4.data :=
    H3.trans H4 (fun x hx ↦ List.mem_append_right _ hx) (by simp) (by simp)
  -- `2772`: the slots freed
  have hwfC := H34.ls.wfG (rs := []) (ro := []) hfG (ret := (Host.addrOf (k + 2778)).toBitVec) (by simp) (by simp)
  have hmC : Match (LEnv st4.data c ([] ++ [(gotAddr "free", 8)]) [1] (Host.addrOf (k + 2778)).toBitVec) pyC st4.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl ⟨H34.ls.rsp, trivial⟩ trivial
      trivial (H34.ls.regGot hfG).2
  obtain ⟨lv, hw, hall⟩ := okPC_run
  refine walk_cases hp hw hwfC (fun lf hlf ↦ ?_) pc4 hmC fun lf hlf st5 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okPC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.2]; trivial
    · rw [h.1.1.1.1.1]; rfl
  obtain ⟨hm5, hcs, hpc5⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okPC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨hs5, hwi5⟩, hsp5⟩, hkr5⟩, hdi5⟩, hko5⟩
  · have h1 : CmpOp.apply .eq .W64 (Env.load _ 0 112 8) (BitVec.ofNat 64 0) = true := mem_of_allOf hcs hc
    rw [eval_load (r := 0) (hw4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h112)] at h1
    rw [ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide), decide_eq_true_eq] at h1
    omega
  rw [hs5] at hpc5
  have kr5 := keepR_get hkr5 hm5 (m := st4.data) fun _ ↦ rfl
  refine H34.walkFree (Ls' := []) hSi hfree (H34.step hm5 hwfC rfl rfl rfl hwi5 hko5 (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h)
    (r' := 8) hsp5 (keepR_rbp hkr5)) hpc5.1 hpc5.2 (b := (p, 128 * T)) ((hm5.regs .rdi _ hdi5).trans (eval_load64 (r := 0)
      (hw4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h208))) (by simp) (by simp)
    fun st6 σ6 hpc6 hr6 A6 _ ↦ .done _ (.inr ⟨hpc6, _, σ6, ?_, ⟨?_, fun q hq ↦ ⟨fun h ↦ (hQo q hq).1 (.inl h), (hQo q hq).2.1⟩⟩,
      ?_, ?_, fun x hx hn ↦ ?_, fun x hx ↦ List.mem_cons.mp (hlv ▸ k4 x (A6.back x hx)),
      fun q hq ↦ (hQo q hq).2.2, (hr6 .r13 (by decide)).trans ((kr5 .r13 (by simp)).trans r4)⟩)
  · exact (H34.trans A6.hp (by simp) (fun _ h ↦ h) (by simp)).ls.sub fun _ h ↦ .inl h
  · exact A6.live _ hQ4 fun h ↦ hQn (List.mem_append_right _ h)
  · exact fun n hn t ht ↦ (q4 n hn t ht).of_agree fun i hi ↦
      A6.cont (reg st2.data .rax, 3640) hQ4 (fun h ↦ hQn (List.mem_append_right _ h)) (fun q hq ↦ (hQo q hq).2.1) _ (by
        rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))
  · exact ⟨A6.th.1.trans (t4.1.trans ht2.1), A6.th.2.trans (t4.2.trans ht2.2)⟩
  · refine A6.live x (l4 x ?_ hn) fun h ↦ hn (List.mem_append_right _ h)
    rw [hlv]; exact List.mem_cons_of_mem _ hx

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
