module

public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A walk's exits under a run (x86-64): the walks and the frees

`Ends/Drop.lean`'s calls under the run `E`: `denv_meetsE` is a walk in an exit's environment (`denv`), whose frame is the run's and whose extra region is the
run's to read; `Dropping.free_leafE`, `DroppingH.free_leafE` a walk's leaf that calls `free` on a live block that no other claim shares.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks toNat_sub_of_le scratchRet_iff scratch_iff eraseAll_concat)
open ProverX64V3Clmul.Execute.SegWalk (Owns)
open ProverX64V3Clmul.Hints (inRange_off0)

public section
variable [Host] {E : RunCfg}

/-- **`walk_meets` under the run `E`.** -/
theorem walk_meetsE (hE : E.Ok) {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hpl : NativeRustcX64.Placed code k) {cuts : List Nat} {i r : Nat}
    {S : SState} {sps : List LSpec} (hw : ∃ lv, run code jt cuts i S = some lv ∧ meets lv sps = true) {env : Env} (hwf : env.WFRo)
    (hret : env.ret = (Host.addrOf (k + r)).toBitVec) (hc : callsTo r sps = true) {st : MachineState}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, E.Rd st.data.dmem (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n, E.Wr st.data.dmem (b + BitVec.ofNat 64 i))
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ sp ∈ sps, ∀ (lf : Leaf) st', LeafIs lf sp → lf.Holds env k st' → Eventually E.tr R st') : Eventually E.tr R st := by
  obtain ⟨lv, hrun, hmt⟩ := hw
  exact walkE hE hpl hrun hwf (LoopEnv.allOf_forall (retOk_of_meets hret hmt hc)) hRd hWr hpc hm (LoopEnv.allOf_forall fun lf hlf st' h ↦
    let ⟨sp, hsp, his⟩ := meets_mem hmt lf hlf
    cont sp hsp lf st' his h)

/-- **A walk in an exit's environment under the run `E`**: the frame is the run's, the extra region (at most one) the run's to read. -/
theorem denv_meetsE (hE : E.Ok) {F : Nat} {R : BitVec 64} (hF : Owns E (InRange (R - 8#64) F)) {code : List Directive} {jt : List (Nat × Nat)} {k : Nat}
    (hpl : NativeRustcX64.Placed code k) {cuts : List Nat} {i r : Nat} {S : SState} {sps : List LSpec}
    (hw : ∃ lv, run code jt cuts i S = some lv ∧ meets lv sps = true) {st : MachineState} {ex : List Region} {ret : BitVec 64} (hlen : ex.length ≤ 1)
    (hex : ∀ e ∈ ex, ∀ q, InRange e.1 e.2 q → E.Rd st.data.dmem q) (hwf : (denv F R st.data ex ret).WFRo) (hret : ret = (Host.addrOf (k + r)).toBitVec)
    (hc : callsTo r sps = true) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (denv F R st.data ex ret) S st.data) {Q : MachineState → Prop}
    (cont : ∀ sp ∈ sps, ∀ (lf : Leaf) st', LeafIs lf sp → lf.Holds (denv F R st.data ex ret) k st' → Eventually E.tr Q st') : Eventually E.tr Q st := by
  refine walk_meetsE hE hpl hw hwf hret hc (fun j b n hj i hi ↦ ?_) (fun j b n hj hro i hi ↦ ?_) hpc hm cont
  · change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[j]? = some (b, n) at hj
    rcases j with _ | _ | j
    · cases hj
      exact (hF _ _ (inRange_off0 hi)).1
    · cases hj
      exact hE.got _ "free" (by decide) (by decide) _ (inRange_off0 hi)
    · simp only [List.getElem?_cons_succ] at hj
      exact hex _ (List.mem_of_getElem? hj) _ (inRange_off0 hi)
  · change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[j]? = some (b, n) at hj
    change j ∉ [1, 2] at hro
    rcases j with _ | _ | _ | j
    · cases hj
      exact (hF _ _ (inRange_off0 hi)).2
    · simp at hro
    · simp at hro
    · simp only [List.getElem?_cons_succ] at hj
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj

/-- **A call of `free` on a live block off the callee's stack**, which no other claim shares, under the run `E` (`KeccakGkr.free_call_off`). -/
theorem free_call_offE (hE : E.Ok) {σ : RtState} {S n : Nat} (hbud : E.rt.budget ≤ S) {st : MachineState} (hstk : E.OnStk S st.data) {R : MachineState → Prop}
    (hpc : st.pc = Kraken.label! "free") (hpre : RtPre E.rt S σ st.data) (hdf : CallRule st.data) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i)) (hthaw : ∀ q, InRange (reg st.data .rdi) n q → ¬ E.Frozen st.data.dmem q)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.df = false →
      Frame E.rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → HoleKept st.data st'.data → Eventually E.tr R st') : Eventually E.tr R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bindR (hE.free S hbud σ n m ⟨⟨hpre, hlive, hoff, hdf, hthaw⟩, hstk⟩) fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhk⟩
  · exact absurd h0 (hpre.2.2.1.2.2 _ hlive).2.2.1
  · exact cont st' σ' h1 h2 hpost.regs h4 (ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h) hl hhk

variable {rt : Runtime} {Sc F : Nat} {R : BitVec 64} {σ σ' : RtState} {bl d : List Region} {me m : MachineData} {EW X : BitVec 64 → Prop}

/-- **A walk's leaf that calls `free`** (through `t`, which holds its address), its only write the
call's return address, RDI a live block of the loop's: `free` takes it back and returns past the
call, RSP `R`, the callee-saved registers as at the leaf, in `Dropping` with the block given
back. -/
theorem Dropping.free_leafE (hE : E.Ok) (hrt : rt = E.rt) (hbud : E.rt.budget ≤ Sc) (hstk : ∀ q, scratchRet me (Sc + 8) q → E.Stk q) (B : Base rt Sc F R σ bl me)
    (D : Dropping rt Sc R σ EW X me d σ' m) (hd : ∀ x ∈ d, x ∈ bl) {ex : List Region}
    {ret : BitVec 64} (hwf : (denv F R m ex ret).WFRo) {lf : Leaf} {k i : Nat} {st : MachineState}
    (hl : lf.Holds (denv F R m ex ret) k st) {t : Sym} (hstop : lf.stop = .callAt t i)
    (ht : t.eval (denv F R m ex ret) = (Kraken.label! "free").toBitVec)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {x : Sym} (hrdi : lf.S.reg .rdi = some x) {b : Region}
    (hx : x.eval (denv F R m ex ret) = b.1) (hbl : b ∈ bl)
    (hlive : b ∈ σ'.live) (hthaw : ∀ d', SameOutside m.dmem d' (InRange (R - 8#64) 8) → ∀ q, InRange b.1 b.2 q → ¬ E.Frozen d' q)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) → Dropping rt Sc R σ EW X me (d ++ [b]) σ'' st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      HoleKept m st'.data → Eventually E.tr Q st') :
    Eventually E.tr Q st := by
  subst hrt
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨hR1, hR2⟩ := B.R_bounds
  have hb0 : (denv F R m ex ret).base 0 = R - 8#64 := Env.base_eq rfl
  have hrsp1 : rspOf st.data = R - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (denv F R m ex ret).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st.data .rdi = b.1 := (hm.regs .rdi _ hrdi).trans hx
  have hR8 : (R - 8#64).toNat = R.toNat - 8 := B.R8
  have hso : SameOutside m.dmem st.data.dmem (InRange (R - 8#64) 8) := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change ((R - 8#64, F) :: (gotAddr "free", 8) :: ex)[0]? = some (b', sz) at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
      have hb1 : b' = R - 8#64 := (congrArg Prod.fst hb').symm
      subst hb1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8]
      change (R - 8#64).toNat + 0 ≤ q.toNat at h1
      change q.toNat < (R - 8#64).toNat + 0 + 8 at h2
      omega)
  have hpre : RtPre E.rt (Sc + 8) σ' m := D.rtPre B hd
  have hk : Kept m.dmem st.data.dmem := hm.kept_ro hwf
  have hpre2 : RtPre E.rt Sc σ' st.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (j := 8) hpre (by rw [hrsp1, D.rsp]) hk
      (by rw [D.rsp]; exact hso)
  have hf1 : Frame E.rt σ' σ' (InRange (R - 8#64) 8) (fun _ ↦ False) m st.data :=
    ProverX64V3Clmul.KeccakGkr.Frame.of_writes hpre hk hso fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
      rw [scratchRet_iff (by rw [D.rsp]; omega) (by rw [D.rsp]; omega), D.rsp]
      omega
  have hpcf : st.pc = Kraken.label! "free" := by rw [hpc.1, ht]; simp
  have hin8 : ∀ q, scratchRet st.data Sc q → scratchRet me (Sc + 8) q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hrsp1, hR8]; omega) (by rw [hrsp1, hR8]; omega), hrsp1, hR8] at hq
    rw [scratchRet_iff (by rw [B.rsp]; omega) (by rw [B.rsp]; omega), B.rsp]
    omega
  refine free_call_offE (n := b.2) hE hbud (fun q hq ↦ hstk q (hin8 q hq)) hpcf hpre2 (.of_push B.al hrsp1 (hm.df.trans D.df)) (by rw [hrdi1]; exact hlive)
    (fun i hi hs ↦ B.block_off hbl (by rw [hrdi1]; exact inRange_off0 hi) (hin8 _ hs)) (by rw [hrdi1]; exact hthaw _ hso)
    fun st' σ'' hpc' hrsp' hsv hdf' hf hl' hhk ↦
      cont st' σ'' (hpc'.trans hpc.2) ⟨?_, hdf', ?_, ?_, D.xw⟩ hsv
        ((HoleKept.of_sameOutside hso fun q hq ↦ hpre.1.isSome_of_scratch (S' := 8) (by omega)
          (by unfold scratch; rw [D.rsp]; exact hq)).trans hhk)
  · rw [hrsp', hrsp1]
    exact BitVec.sub_add_cancel _ _
  · refine (D.frame.trans (hf1.trans hf)).mono (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with hq | hq | hq
      · exact hq
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8] at hq
        exact .inl (B.cs_iff.mpr (by omega))
      · rw [scratch_iff (by rw [hrsp1, hR8]; omega), hrsp1, hR8] at hq
        exact .inl (B.cs_iff.mpr (by omega))
    · rcases hq with hq | hq | hq
      · exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inl hq)
      · exact hq.elim
      · rw [hrdi1] at hq
        exact ProverX64V3Clmul.KeccakGkr.InBlocks.concat (.inr hq)
  · rw [hl', hrdi1, D.live, eraseAll_concat]

/-- **`Dropping.free_leafE`, the hole kept**: the leaf's write is to the stack, `free`'s post leaves
the hole alone. -/
theorem DroppingH.free_leafE (hE : E.Ok) (hrt : rt = E.rt) (hbud : E.rt.budget ≤ Sc) (hstk : ∀ q, scratchRet me (Sc + 8) q → E.Stk q) (B : Base rt Sc F R σ bl me)
    (D : DroppingH rt Sc R σ EW X me d σ' m) (hd : ∀ x ∈ d, x ∈ bl) {ex : List Region}
    {ret : BitVec 64} (hwf : (denv F R m ex ret).WFRo) {lf : Leaf} {k i : Nat} {st : MachineState}
    (hl : lf.Holds (denv F R m ex ret) k st) {t : Sym} (hstop : lf.stop = .callAt t i)
    (ht : t.eval (denv F R m ex ret) = (Kraken.label! "free").toBitVec)
    (hmem : lf.S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {x : Sym} (hrdi : lf.S.reg .rdi = some x) {b : Region}
    (hx : x.eval (denv F R m ex ret) = b.1) (hbl : b ∈ bl)
    (hlive : b ∈ σ'.live) (hthaw : ∀ d', SameOutside m.dmem d' (InRange (R - 8#64) 8) → ∀ q, InRange b.1 b.2 q → ¬ E.Frozen d' q)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + i) →
      DroppingH rt Sc R σ EW X me (d ++ [b]) σ'' st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually E.tr Q st') :
    Eventually E.tr Q st :=
  D.toDropping.free_leafE hE hrt hbud hstk B hd hwf hl hstop ht hmem hrsp hrdi hx hbl hlive hthaw
    fun st' σ'' hpc' D' hsv hhk ↦ cont st' σ'' hpc' ⟨D', D.hole.trans hhk⟩ hsv

end

end ProverX64V3Clmul.Execute.Ends
