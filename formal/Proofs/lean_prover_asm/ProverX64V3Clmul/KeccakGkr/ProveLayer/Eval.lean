module

public import ProverX64V3Clmul.KeccakGkr.HoleLift
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Spec
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Pay
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
import ProverAsm.Heavy

/-!
# `skip_sums`' evaluation table (x86-64)

`polyEval_hole`: `PolyEval::new`'s contract with the hole left alone. `table_run`: `2778` to `2784`, the call
`PolyEval::new(s, 56)` from `prove_layer`'s frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

@[expose] public section

/-- **`PolyEval::new`'s contract as `prove_layer` takes it**: a return with the hole of the C library's data left alone, or a failed allocation. -/
def PolyEvalAt [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, SpecOrAbort (Kraken.label! PolyEvalNew.entryLabel) (PolyEval.PolyEvalPre rt S σ s)
    fun m m' ↦ PolyEval.PolyEvalPost rt S σ s m m' ∧ HoleKept m m'

end

public section

section
variable [Host] {rt : Runtime} {S k kp : Nat}

/-- **`PolyEval::new`'s contract, the hole left alone.** -/
theorem polyEval_hole (hp : Placed PolyEvalNew.code k) (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp)
    (hmal : MallocSpec rt S) (hset : MemsetSpec rt S) (hmove : MemmoveSpec rt S) (hfree : FreeSpec rt S) :
    PolyEvalAt rt S := by
  intro σ s m hm
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  have hA : ∀ {a : BitVec 64} {n T : Nat}, Area T σ m a n → Area T (withHole σ m.dmem) m a n := fun h ↦
    ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ not_own_withHole hn (h.1 i hi) (h.2.2.2 i hi)⟩
  refine (PolyEval.polyEval_spec_placed hp hpp (malloc_hole hmal) (memset_hole hset) (memmove_hole hmove) (free_hole hfree) (withHole σ m.dmem) s m
    { hm with rt := rtPre_withHole hm.rt, out := hA hm.out, xp := hA hm.xp, one := hA hm.one, spill := hA hm.spill }).mono fun st h ↦
    h.imp_left fun ⟨h1, h2, hsv, hdf, τ, cap, buf, c1, c2, c3, htb, hF, hl⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', rfl, hF', hn'⟩ := hF.unholed hn
  exact ⟨⟨⟨hsv.1, fun p hp hm' ↦ hsv.2 p (not_own_withHole hn hm' hp) hm'⟩, hdf, σ', cap, buf, c1, c2, c3, htb, hF',
    hl.imp_right fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, fun i hi ↦ (d i hi).elim (fun h ↦ h.imp_right (hn _)) .inr⟩⟩, fun p hp hu ↦ hn' p ⟨hp, hu⟩⟩

end

end

@[expose] public section

/-- The cuts. -/
abbrev tbCuts : List Nat := [2778, 2784, 2852, 2911, 2953]

end

public section

sym_walk ktbA := run code jumpTargets (tbCuts.erase 2778) 2778 suD

@[expose] def okTA (lf : Leaf) : Bool :=
  decide (lf.stop = .call PolyEvalNew.entryLabel 2784) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .r13] lf.S && decide (lf.S.reg .rdi = some (.ptr 0 5328)) && decide (lf.S.reg .rsi = some (.ptr 0 2000)) &&
    decide (lf.S.reg .rdx = some (.lit 56)) && keepsBy 0 74480 [(0, 16)] lf.S.mem

theorem okTA_run : ∃ lv, run code jumpTargets (tbCuts.erase 2778) 2778 suD = some lv ∧ lv.all okTA = true :=
  ⟨_, ktbA, by heavy_decide⟩

end

@[expose] public section

/-- The words that `powers` reads, its constants, are the caller's. -/
structure EvalConsts [Kraken.Labels] (X : BitVec 64 → Prop) (d : DataMem) : Prop where
  oneX : ∀ q, InRange (addrOf oneLabel) 4 q → X q
  spillX : ∀ q, InRange (addrOf spillLabel) 16 q → X q
  oneNw : NoWrap (addrOf oneLabel) 4
  spillNw : NoWrap (addrOf spillLabel) 16
  oneB : BytesAt d (addrOf oneLabel) [1, 0, 0, 0]
  spillB : BytesAt d (addrOf spillLabel) spillBytes
  spill16 : (addrOf spillLabel).toNat % 16 = 0

/-- The `56` byte tables of `s` at `B`. -/
def TabAt (d : DataMem) (B : BitVec 64) (s : F192) : Prop := ∀ k < 56, ∀ b < 256, ∃ e : F192,
  F192At d (B + BitVec.ofNat 64 (6144 * k + 24 * b)) e ∧
    e.toE = ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE 56 k b

end

public section

section
variable [Host] {k kn kp : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {σ : RtState}

/-- **The evaluation tables built** (`2778` to `2784`): `PolyEval::new(s, 56)` at the frame's `5328`, or an allocation inside it is refused. -/
theorem table_run (hp : Placed code k) (hpn : Placed PolyEvalNew.code kn)
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) {Sp : Nat} (hSp : Sp + 6760 ≤ c.S)
    (hmal : MallocSpec c.rt Sp) (hset : MemsetSpec c.rt Sp) (hmove : MemmoveSpec c.rt Sp) (hfree : FreeSpec c.rt Sp)
    {Ls : List (BitVec 64 × Nat)} {dr : List (Nat × Nat)} {m0 : MachineData} {s : F192} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2778)) (H0 : Hp c 16 X Ls dr m0 σ st.data) (hc : EvalConsts X st.data.dmem)
    (hsA : F192At st.data.dmem (c.base + BitVec.ofNat 64 2000) s) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2784) ∧ ∃ B σ',
      Hp c 16 X Ls [(0, 16), (5328, 5352)] st.data σ' st'.data ∧ σ'.live = (B, 344064) :: σ.live ∧
      (∀ q, InRange B 344064 q → ¬ XL X Ls q ∧ ¬ skipK.Stk c q) ∧ SameThreads σ σ' ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 5328) 8 56 ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 5336) 8 B.toNat ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 5344) 8 56 ∧ TabAt st'.data.dmem B s ∧
      reg st'.data .r13 = reg st.data .r13)) st := by
  have H := H0.rebase
  obtain ⟨hm, hwf⟩ := suD_match H.ls (Host.addrOf (k + 2784)).toBitVec
  obtain ⟨lv, hw, hall⟩ := okTA_run
  refine andReach (walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ .done _ fun q1 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okTA, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okTA, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hsi⟩, hdx⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  obtain ⟨H1, o1⟩ := H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16), (5328, 5352)]) (by simp)
    (fun ab hab ↦ by rw [List.mem_singleton.mp hab]; simp) (r' := 8) hsp (keepR_rbp hkr)
  have L1 := H1.ls
  have hf := L1.fr
  have hfN : c.base.toNat + 74480 ≤ 2 ^ 64 := hf.frame_nw
  have hdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 5328 := (hm1.regs .rdi _ hdi).trans
    (congrArg (c.base + ·) (show BitVec.ofInt 64 5328 = BitVec.ofNat 64 5328 by decide))
  have hsi1 : reg st1.data .rsi = c.base + BitVec.ofNat 64 2000 := (hm1.regs .rsi _ hsi).trans
    (congrArg (c.base + ·) (show BitVec.ofInt 64 2000 = BitVec.ofNat 64 2000 by decide))
  have hdx1 : reg st1.data .rdx = 56#64 := hm1.regs .rdx _ hdx
  have hS : Sp + PolyEval.frameBytes + powersFrame + 8 ≤ c.S := by
    unfold PolyEval.frameBytes powersFrame; omega
  have hrt := L1.rtPre hS
  have hNs : NoWrap (rspOf st1.data - BitVec.ofNat 64 (Sp + PolyEval.frameBytes + powersFrame))
      (Sp + PolyEval.frameBytes + powersFrame + 8) := by
    obtain ⟨h1, h2, -⟩ := hrt.1
    unfold NoWrap
    rw [toNat_sub_of_le h1]; omega
  have hoN : ∀ {o n : Nat}, o + n ≤ 74480 → NoWrap (c.base + BitVec.ofNat 64 o) n := fun {o n} h ↦ by
    unfold NoWrap
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (c.base + BitVec.ofNat 64 o).isLt; omega
    · rw [hf.base_add (show o < 74480 by omega)]; omega
  have hAf : ∀ {o n : Nat}, 16 ≤ o → 0 < n → o + n ≤ 74480 →
      Area (Sp + PolyEval.frameBytes) σ st1.data (c.base + BitVec.ofNat 64 o) n := fun {o n} h16 hn ho ↦ by
    refine ⟨fun i hi ↦ ?_, hoN ho, apart_of_off (hoN ho) hNs hn (Nat.succ_pos _) fun q hq hin ↦ ?_, fun i hi ↦ ?_⟩
    · rw [add_add_ofNat]; exact (L1.frameAt (by omega)).1
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      rw [add_add_ofNat] at hin
      exact L1.offScratch hS (by omega) (by omega) hin
    · rw [add_add_ofNat]; exact (L1.frameAt (by omega)).2
  have hAx : ∀ {a : BitVec 64} {n : Nat}, 0 < n → NoWrap a n → (∀ q, InRange a n q → X q) →
      Area (Sp + PolyEval.frameBytes) σ st1.data a n := fun {a n} hn hN hX ↦
    ⟨fun i hi ↦ (L1.keep _ (.inl (hX _ (inRange_of_lt _ hi)))).2.1, hN,
      apart_of_off hN hNs hn (Nat.succ_pos _) fun q hq hin ↦
        L1.off q (.inl (hX q hq)) (scratchRet_stk hf L1.rsp hS hin),
      fun i hi ↦ (L1.keep _ (.inl (hX _ (inRange_of_lt _ hi)))).2.2⟩
  have hbx : ∀ {a : BitVec 64} {n : Nat} {bs : List UInt8}, bs.length = n → (∀ q, InRange a n q → X q) →
      BytesAt st.data.dmem a bs → BytesAt st1.data.dmem a bs := fun hl hX hb i hi ↦
    ((L1.keep _ (.inl (hX _ (inRange_of_lt _ (hl ▸ hi))))).1).trans (hb i hi)
  have hof : ∀ {o n : Nat} {a : BitVec 64} {l : Nat}, 0 < n → 0 < l → o + n ≤ 74480 → NoWrap a l → (∀ q, InRange a l q → X q) →
      Apart (c.base + BitVec.ofNat 64 o) n a l := fun {o n a l} hn hl ho hN hX ↦
    apart_of_off hN (hoN ho) hl hn fun q hq hin ↦ by
      obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hin
      rw [add_add_ofNat] at hq
      exact L1.off _ (.inl (hX _ hq)) (hf.frame_stack (show _ < 74480 by omega))
  have hsA1 : F192At st1.data.dmem (c.base + BitVec.ofNat 64 2000) s := by
    have hw : ∀ {o : Nat} {v : BitVec 64}, 16 ≤ o → o + 8 ≤ 5328 → KeccakF.WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) v →
        KeccakF.WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) v := fun {o v} h16 ho hv i hi ↦ by
      rw [List.length_map, List.length_range] at hi
      have := hv i (by rw [List.length_map, List.length_range]; exact hi)
      rw [add_add_ofNat] at this ⊢
      rw [L1.frame (o + i) (by omega) fun ab hab ↦ ?_]
      · exact this
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl <;> simp only <;> omega
    obtain ⟨h1, h2, h3⟩ := hsA
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at h2
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat] at h3
    refine ⟨hw (by decide) (by decide) h1, ?_, ?_⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]; exact hw (by decide) (by decide) h2
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]; exact hw (by decide) (by decide) h3
  have hpre : PolyEval.PolyEvalPre c.rt Sp σ s st1.data :=
    { rt := hrt, df := L1.df
      rsp16 := by
        rw [L1.rsp, hf.base_add (o := 8) (show 8 < 74480 by decide)]
        have := hf.al; omega
      n := by rw [hdx1]; decide
      got := by
        refine ⟨fun l hl ↦ ?_, ?_⟩
        · have hl' : l ∈ runtimeSyms := (by decide : ∀ l ∈ PolyEval.gotSyms, l ∈ runtimeSyms) l hl
          obtain ⟨hw, hN, -⟩ := L1.rt.2.2.1 l hl'
          refine ⟨bytesAt_of_word hw, hN, ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩
          exact apart_of_off hNs hN (Nat.succ_pos _) (by decide) fun q hq hin ↦ by
            obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hin
            exact hrt.2.2.2.2.2 l hl' i hi hq
        · have hg := L1.rt.2.2.2.2
          refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hne ↦ ?_) (by decide : PolyEval.gotSyms.Nodup)
          have hs : ∀ l ∈ PolyEval.gotSyms, l ∈ runtimeSyms := by decide
          have : Std.Symm fun l l' : Label ↦ Apart (gotAddr l) 8 (gotAddr l') 8 := ⟨fun _ _ h ↦ h.symm⟩
          exact hg.forall (hs a ha) (hs b hb) hne
      out := by rw [hdi1]; exact hAf (by decide) (by decide) (by decide)
      outGot := by rw [hdi1]; exact L1.gotFrame (by decide)
      xp := by rw [hsi1]; exact hAf (by decide) (by decide) (by decide)
      x := by rw [hsi1]; exact hsA1
      one := hAx (by decide) hc.oneNw hc.oneX
      oneBytes := hbx rfl hc.oneX hc.oneB
      spill := hAx (by decide) hc.spillNw hc.spillX
      spillBytes := hbx rfl hc.spillX hc.spillB
      spill16 := hc.spill16
      outX := by
        rw [hdi1, hsi1]; unfold Apart
        rw [hf.base_add (o := 5328) (show _ < 74480 by decide), hf.base_add (o := 2000) (show _ < 74480 by decide)]
        omega
      outOne := by rw [hdi1]; exact hof (by decide) (by decide) (by decide) hc.oneNw hc.oneX
      outSpill := by rw [hdi1]; exact hof (by decide) (by decide) (by decide) hc.spillNw hc.spillX }
  have hst1 : st1 = ⟨st1.data, Kraken.label! PolyEvalNew.entryLabel⟩ := by rw [← hpc1.1]
  rw [hst1]
  refine (eventually_reaches (polyEval_hole hpn hpp hmal hset hmove hfree σ s st1.data hpre)).mono fun st2 ⟨h2, q2⟩ ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, ⟨hsv, hdf2, σ', cap, B, c1, c2, c3, htab, hF, hlv⟩, hhk⟩ | h2
  swap
  · exact .inl (layer_eval (hst1 ▸ q1) rfl q2 h2)
  have hn : (reg st1.data .rdx).toNat = 56 := by rw [hdx1]; rfl
  rw [hn] at hlv htab
  obtain ⟨hcap, hlive, hfresh⟩ := (hlv.resolve_left fun h ↦ absurd h.1 (by decide)).2
  rw [hdi1] at c1 c2 c3 hF
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at c2
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, hdx1] at c3
  rw [hcap, hdx1] at c1
  have L2 := L1.call hS (D := fun _ ↦ False) (Skip.Frame.of_base hF hhk) hrsp2 hdf2 (hsv.1 .rbp rfl) (fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl hq
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
      exact .inr (.inl ⟨(5328, 5352), by simp, 5328 + i, by omega, by omega, by omega, add_add_ofNat ..⟩))
    (fun _ h ↦ h.elim) fun _ h ↦ h.elim
  refine .inr ⟨hpc2.trans hpc1.2, B, σ', ⟨L2, fun x hx ↦ by rw [hlive]; exact List.mem_cons_of_mem _ (H.live x hx), H.offX⟩,
    hlive, fun q hq ↦ ?_, hF.2.2.2.2.2.2, ProverX64V3Clmul.Trace.wordAt_of_bytesAt c1,
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt c2, ProverX64V3Clmul.Trace.wordAt_of_bytesAt c3, htab,
    (hsv.1 .r13 (by decide)).trans (kr .r13 (by simp))⟩
  obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
  rcases hfresh i hi with h | h
  · exact ⟨fun hX ↦ (L1.keep _ hX).2.2 h, fun hs ↦ (L1.stk _ hs).2.1 h⟩
  · exact ⟨fun hX ↦ not_isNone_of_isSome (L1.keep _ hX).2.1 h, fun hs ↦ not_isNone_of_isSome (L1.stk _ hs).1 h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
