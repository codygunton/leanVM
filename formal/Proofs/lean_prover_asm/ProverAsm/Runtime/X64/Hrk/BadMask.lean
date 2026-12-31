module

public import ProverAsm.Runtime.X64.Hrk.Main
import all ProverAsm.Runtime.X64.Hrk.Walks
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks
import all ProverAsm.Runtime.X64.Hrk.PathTest
import all Kraken.X64.Semantics
import ProverAsm.Heavy

/-!
# `hashmap_random_keys` gives up with other bytes at `.LCPI1124_0`, whatever the library answers (x86-64)

`BadCall d`: in the memory `d` the mark of `getrandom` is `0`, `DEVICE` is not opened, and the 16 bytes at `.LCPI1124_0` are all `8`, and not the image's.
**`leaf_bad`**: from such a state of `LeafPre` the function comes to the entry of `core::result::unwrap_failed`. The pinned test finds a zero byte in the path `/dev/urandom`, so the code calls neither `open64` nor any other function of the library.
No contract of the library is a premise.

These bytes are not in the pinned assembly (`pathMask`). The file says nothing of a process that has the image's bytes.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The 16 bytes at `.LCPI1124_0` are all `8`. -/
def BadMask [Kraken.Labels] (d : DataMem) : Prop := BytesAt d (la ".LCPI1124_0") (List.replicate 16 8)

/-- **A memory from which the function gives up**: the mark of `getrandom` `0`, `DEVICE` not opened, other bytes at the path's constant. -/
def BadCall [Kraken.Labels] (d : DataMem) : Prop := WordAt d (la hrkAvail) 1 0 ∧ WordAt d (la hrkDevice) 4 3 ∧ BadMask d

end

public section

theorem not_pathMask [Kraken.Labels] {d : DataMem} (h : BadMask d) : ¬ PathMaskAt d := fun h' ↦
  absurd ((h' 0 (by decide)).symm.trans (h 0 (by decide))) (by decide)

/-- The constant keeps these bytes. -/
theorem BadMask.keep [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {W : BitVec 64 → Prop} (h : BadMask m.dmem) (he : Base rt S σ m) (hr : Run rt σ σ' W m m')
    (hW : ∀ p, W p → scratchRet m S p ∨ Stat p) : BadMask m'.dmem := fun i hi ↦ by
  obtain ⟨h1, h2, h3⟩ := he.read_ok (r := (la ".LCPI1124_0", 16)) (by simp [hrkReads, hrkImageReads]) hi
  exact (hr.get_eq (he.img.2.2.2.2.2.1 i hi) h1 fun hw ↦ (hW _ hw).elim h2 h3).trans (h i hi)

namespace Dev

open ProverX64V3Clmul.Runtime.DeviceInit (code jumpTargets)

/-- A word of bytes `8`, and what the test's packed word is with them. -/
@[expose] def eights : Nat := 0x0808080808080808
@[expose] def halves : Nat := 0x8080808000000000

@[expose] def badW : List Write := [⟨4, 0, 8, .lit eights⟩, ⟨4, 8, 8, .lit eights⟩]

/-- After the comparison of the path with zero, with these bytes. -/
@[expose] def badS (v : Nat) : SState := { bodyS [vlit .mm0 0 ones, vlit .mm1 v ones, vlit .mm2 ones ones, vlit .mm3 ffs ffs] with known := badW ++ (bodyS []).known }

@[expose] def badOk (v : Nat) : Bool := match run code jumpTargets [] 29 (badS v) with
  | some [lf] => decide (lf.stop = .stuck 34) && decide (lf.S.mem = []) && decide (lf.S.vreg .mm0 = some [.lit 0, .lit tops]) &&
      [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15].all fun r ↦ decide (lf.S.reg r = (badS v).reg r)
  | _ => false

theorem badOk_all : ∀ v ∈ masks, badOk v = true := by decide +kernel

theorem badOk_run {v : Nat} (h : badOk v = true) : ∃ lf, run code jumpTargets [] 29 (badS v) = some [lf] ∧ lf.stop = .stuck 34 ∧ lf.S.mem = [] ∧
    lf.S.vreg .mm0 = some [.lit 0, .lit tops] ∧ ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15], lf.S.reg r = (badS v).reg r := by
  unfold badOk at h
  generalize run code jumpTargets [] 29 (badS v) = o at h ⊢
  match o, h with
  | some [lf], h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨lf, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem eight_bytes : ∀ i < 8, some (8 : UInt8) = some (byteOf (BitVec.ofNat 64 eights) i) := by decide

/-- The closure's return with its error, the state's word `2`. -/
@[expose] def GoalB [Host] (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ : RtState) (mi m1 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ Post V e rt S σ mi m1 st.data ∧ WordAt st.data.dmem (sa mi 136) 4 2

section
variable [Host] {V : Seen} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {mi m1 m : MachineData} {e : BitVec 64} {k : Nat}

/-- `vpacksswb` on the word of the failed test. -/
theorem step_pack_bad (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 34)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 35) ∧ st'.data.regs = st.data.regs ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      (Two st.data .mm0 0 tops → Two st'.data .mm0 halves halves)) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  have hc : ProverX64V3Clmul.Runtime.DeviceInit.code[34]? = some (.instr (.avx .W64 .W128 (.vpackss .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm0))
      (.avx (.xmm .mm0))))) := by decide +kernel
  refine Eventually.step1 (Host.eventually_of_interpE (env := Env.ofMachine m []) (Cfg.placed_infix hp hc) ?_)
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  have hk := setAvxReg_keep m (w := .W128)
  refine ⟨rfl, (hk _ _).1, (hk _ _).2.1, (hk _ _).2.2, fun h i hi ↦ ?_⟩
  rw [setAvxReg_get, ite_eq_left rfl, zmms_get, h.val (x := BitVec.ofNat 512 (tops * 2 ^ 64)) (by decide +kernel)]
  revert i
  decide +kernel

/-- **The closure's end**, from a leaf that popped the caller's registers. -/
theorem end_bad (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hM : Mid rt S σ0 mi m1 σ m) {S1 : SState}
    {st : MachineState} {ret : BitVec 64} (hm : Match (env mi m ret) S1 st.data) (hk : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (InLim (env mi m ret) [(1, 0, 32), (2, 0, 4), (3, 0, 4)]))
    (hrsp : S1.reg .rsp = some (.ptr 0 472)) (hpops : AllOf (fun q ↦ S1.reg q.1 = some (.load 0 q.2 8)) pops)
    (hkeep : S1.reg .r12 = some (.reg .r12) ∧ S1.reg .r13 = some (.reg .r13))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 464 8).eval (env mi m ret)))
    (h2 : WordAt st.data.dmem (sa mi 136) 4 2) (h : ∃ w, WordAt st.data.dmem (sa mi 136) 4 w ∧ (w = 0 ∧ WordAt st.data.dmem (sa mi 24) 8 0 ∨
      ∃ v : BitVec 64, v ≠ 0#64 ∧ WordAt st.data.dmem (sa mi 24) 8 v.toNat ∧ (PathMaskAt mi.dmem → OpenFailed V e))) :
    Eventually (step1 Host.exe) (GoalB V e rt S σ0 mi m1) st := by
  have ld : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ saves m1 → o ≤ 640 →
      (Sym.load 0 o 8).eval (env mi m ret) = x :=
    fun {o x} h hle ↦ load_reg (a := sa mi (640 - o)) (sa_add hle) (hM.saved (o, x) h)
  have hle : ∀ q ∈ pops, q.2 ≤ 640 := by simp [pops]
  have pop := popped hm hpops (f := fun r ↦ m1.regs.get64 r) fun q hq ↦ ld (pops_saves q hq) (hle q hq)
  have hr : Run rt σ σ (Wd S mi) m st.data := run_of he hS hM.run hk (fun p hp ↦ hs p fun h ↦ hp
    ((end_lim he hS h).elim (.inr ∘ .inl) fun h ↦ h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inr)))
    (fun _ hp ↦ hp) (he.base.os_same hs fun p h ↦ (end_lim he hS h).elim (os_sa he.base (by omega) (by decide)) fun h ↦
      h.elim (os_dev4 he.base) (os_sa he.base (by omega) (by decide)))
  refine .done _ ⟨?_, ?_, ⟨⟨σ, hM.run.trans hr⟩, fun r hr ↦ ?_,
    hm.df.trans hM.regs.2.2.2.2.2, h⟩, h2⟩
  · rw [hpc, ld (o := 464) (x := (retOf m1).toBitVec) (by simp [saves]) (by simp)]
    exact Int64.ofBitVec_toBitVec _
  · have h : st.data.regs.get64 .rsp = _ := hm.regs .rsp _ hrsp
    simp only [Sym.eval] at h
    refine h.trans ?_
    rw [show rspOf m1 = _ from he.rsp]
    show sa mi 640 + BitVec.ofNat 64 472 = sa mi 176 + BitVec.ofNat 64 8
    rw [sa_add (by decide), sa_add (by decide)]
  · rcases pops_all hr with rfl | rfl | ⟨o, ho⟩
    · exact (hm.regs .r12 _ hkeep.1).trans hM.keep.1
    · exact (hm.regs .r13 _ hkeep.2).trans hM.keep.2
    · exact pop (_, o) ho

/-- **The test of the path fails.** -/
theorem vec_bad (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hb : BadMask mi.dmem) (hp : NativeRustcX64.Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 26)) (hM : Mid rt S σ0 mi m1 σ st.data)
    (hv0 : Two st.data .mm0 0 ones) (hv1 : Two st.data .mm1 0 0) (hv2 : Two st.data .mm2 ones ones) (hv3 : Two st.data .mm3 ones 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 35) ∧ Mid rt S σ0 mi m1 σ st'.data ∧ Two st'.data .mm0 halves halves) st := by
  have hB := he.base
  refine (step_zx hp hpc).bind fun st1 ⟨hpc1, hr1, hd1, hf1, hg1, hz1⟩ ↦ ?_
  have hM1 := hM.same hr1 hd1 hf1
  have keep : ∀ {r a b}, .mm3 ≠ r → Two st.data r a b → Two st1.data r a b := fun hr h i hi ↦ by
    rw [hg1 _ hr]
    exact h i hi
  refine dwalk he hS hp hM1 (vs := [vlit .mm0 0 ones, vlit .mm1 0 0, vlit .mm2 ones ones, vlit .mm3 ffs ffs]) (kn := [])
    w27 0 [] rfl rfl hpc1 (fun _ h ↦ nomatch h) (fun q hq ↦ ?_) fun lf hlf st2 h2 _ _ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (keep (by decide) hv0).ok
    · exact (keep (by decide) hv1).ok
    · exact (keep (by decide) hv2).ok
    · exact (hz1 hv3).ok
  rw [List.mem_singleton] at hlf
  subst hlf
  have hM2 : Mid rt S σ0 mi m1 σ st2.data := hM1.still he hS h2.1 rfl (by decide +kernel)
  have t0 : Two st2.data .mm0 0 ones := .of h2.1 rfl
  have t2 : Two st2.data .mm2 ones ones := .of h2.1 rfl
  have t3 : Two st2.data .mm3 ffs ffs := .of h2.1 rfl
  have hX : ((Sym.load 0 16 8).eval (env mi st1.data (Host.addrOf (k + 0)).toBitVec)).toNat % 2 ^ 32 = 1836016750 := by
    have ha := all he hS hM1.run
    have hm : Mapped st1.data.dmem (sa mi 624) 8 := fun i hi ↦
      have hs := (sa_byte hB (n := 624) (i := i) (by omega) (by omega)).2
      ha.kept _ (stackOk_mapped hB.rt.1 hs) (hB.rt.2.2.2.1 _ hs)
    have hw := wordAt_self hm
    have hl : wordOf st1.data.dmem (sa mi 624) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    have hv : (Sym.load 0 16 8).eval (env mi st1.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 (wordOf st1.data.dmem (sa mi 624) 8) :=
      load_eval (a := sa mi 624) (sa_add (mi := mi) (n := 640) (j := 16) (by decide)) hw
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    exact low_word hw (hM1.cons (16, 4, 1836016750) (by simp [consts])) (by decide)
  obtain ⟨v, hv, hev⟩ := zeroW_mem hX
  have hv64 : v < 2 ^ 64 := (by decide +kernel : ∀ v ∈ masks, v < 2 ^ 64) v hv
  have hx1 := h2.1.vregs .mm1 [zeroW, .lit ones] (by decide +kernel)
  have hpm2 : BadMask st2.data.dmem := hb.keep hB (all he hS hM2.run) fun _ hp ↦ hp
  obtain ⟨lf, hw, hs, hme, hvr, hrg⟩ := badOk_run (badOk_all v hv)
  · refine dwalk he hS hp hM2 (vs := [vlit .mm0 0 ones, vlit .mm1 v ones, vlit .mm2 ones ones, vlit .mm3 ffs ffs])
      (kn := badW) hw 0 [] (by simp [rets, hs]) (by rw [List.all_cons, writesWithin, hme]; rfl) h2.2.2 (fun w hw i hi ↦ ?_)
      (fun q hq ↦ ?_) fun lf' hlf st3 h3 _ _ ↦ ?_
    · simp only [badW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact (hpm2 (0 + i) (by simp only at hi; show 0 + i < 16; omega)).trans (by rw [List.getElem_replicate]; exact eight_bytes i hi)
      · exact (hpm2 (8 + i) (by simp only at hi; show 8 + i < 16; omega)).trans (by rw [List.getElem_replicate]; exact eight_bytes i hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact t0.ok
      · intro j hj
        refine (hx1 j hj).trans ?_
        match j with
        | 0 => exact hev
        | 1 => rfl
        | _ + 2 => rfl
      · exact t2.ok
      · exact t3.ok
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm3, -, hpc3⟩ := h3
      rw [hs] at hpc3
      have hM3 := hM2.still he hS hm3 hme fun r hr ↦ hrg r hr
      exact (step_pack_bad hp hpc3).mono fun st4 ⟨hpc4, hr4, hd4, hf4, hz4⟩ ↦ ⟨hpc4, hM3.same hr4 hd4 hf4, hz4 (.of hm3 hvr)⟩

/-- **The body with these bytes**: the error of a path with a zero byte, and the state's word `2`. -/
theorem body_bad (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hb : BadMask mi.dmem) (hp : NativeRustcX64.Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 26)) (hM : Mid rt S σ0 mi m1 σ st.data)
    (hv0 : Two st.data .mm0 0 ones) (hv1 : Two st.data .mm1 0 0) (hv2 : Two st.data .mm2 ones ones) (hv3 : Two st.data .mm3 ones 0) :
    Eventually (step1 Host.exe) (GoalB V e rt S σ0 mi m1) st := by
  have hB := he.base
  refine (vec_bad he hS hb hp hpc hM hv0 hv1 hv2 hv3).bind fun st3 ⟨hpc3, hM3, hv⟩ ↦ ?_
  refine dwalk he hS hp hM3 (vs := [vatom .mm0]) (kn := []) w35 45 [(0, 0, 8), (1, 0, 32), (3, 0, 4)] rfl rfl hpc3
    (fun _ h ↦ nomatch h) (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact vecOk_atom rfl) fun lf hlf st4 h4 hk4 hs4 ↦ ?_
  have hwf := env_wf (ret := (Host.addrOf (k + 45)).toBitVec) he hS hM3.run
  have h74 : (Sym.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74").eval (env mi st3.data (Host.addrOf (k + 45)).toBitVec) ≠ 0#64 := hB.img.2.2.2.2.2.2.2
  have hl := hv.ok (env := env mi st3.data (Host.addrOf (k + 45)).toBitVec)
  have h0 : (Sym.vreg .mm0 0).eval (env mi st3.data (Host.addrOf (k + 45)).toBitVec) = BitVec.ofNat 64 halves := hl 0 (by decide)
  have h1 : (Sym.vreg .mm0 1).eval (env mi st3.data (Host.addrOf (k + 45)).toBitVec) = BitVec.ofNat 64 halves := hl 1 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · refine end_bad he hS hM3 h4.1 hk4 (h4.1.sameOutside_within hwf rfl) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨rfl, rfl⟩ h4.2.2 ?_
      (err_written h4.1 rfl h74 fun hpm ↦ absurd hpm (not_pathMask hb))
    have := word_written h4.1 (r := 3) (o := 0) (n := 4) (b := sa mi 136) (sz := 4) rfl (by decide) (v := .lit 2) (fun i hi ↦ by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, h => omega) (by simp only [Sym.eval]; decide)
    rw [show sa mi 136 + BitVec.ofNat 64 0 = sa mi 136 from BitVec.add_zero _] at this
    exact this
  · have h0 := of_decide_eq_true (zero8.symm.trans h4.2.1.1)
    rw [merge8] at h0
    exact absurd h0 (by decide)
  · exfalso
    have hc := h4.2.1.2.1
    simp only [SBool.eval, Sym.eval] at hc h0 h1
    simp only [h0, h1] at hc
    exact absurd hc (by decide +kernel)

/-- **The closure with these bytes.** -/
theorem dev_bad (hS : 640 ≤ S) (hb : BadMask mi.dmem) (hp : NativeRustcX64.Placed code k)
    {st : MachineState}
    (hpc : st.pc = Kraken.label! hrkDeviceClosure) (he : Pre rt S σ0 mi st.data) :
    Eventually (step1 Host.exe) (GoalB V e rt S σ0 mi st.data) st := by
  have hS' : 640 ≤ S := hS
  have hB := he.base
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  have hpc' : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label (j := 0) rfl)
  have hrun0 : Run rt σ0 σ0 (Wd S mi) st.data st.data := Run.of_writes he.run.rtAt (fun _ h ↦ h) (fun _ _ ↦ rfl)
    (fun p hp ↦ he.run.not_own (hB.wr_map (hp.ok hB hS')) (hB.wr_own (hp.ok hB hS')))
    (fun p hp ↦ he.run.kept p (hB.wr_map (hp.ok hB hS')) (hB.wr_own (hp.ok hB hS'))) (fun l hl i hi h ↦ hB.wr_got l hl i hi (h.ok hB hS')) .refl
  have hwf : ∀ ret, (env mi st.data ret).WFRo := fun _ ↦ env_wf he hS' hrun0
  refine walk_run hp wEntry (hwf (Host.addrOf (k + 84)).toBitVec) (rets_ok (j := 84) rfl rfl) hpc'
    (cut_match (vs := []) (regs := [(.rsp, .ptr 0 464), (.rdi, .ptr 1 16), (.rsi, .ptr 3 0)])
      (kn := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 1 24⟩, ⟨1, 16, 8, .ptr 1 0⟩])
      ⟨he.rsp.trans (sa_add (n := 640) (j := 464) (by decide)).symm,
        he.rdi.trans (sa_add (n := 48) (j := 16) (by decide)).symm, he.rsi.trans (BitVec.add_zero _).symm, trivial⟩
      (fun w hw ↦ ?_) fun _ h ↦ nomatch h) [(0, 0, 464), (1, 0, 8)] (fun lf hlf ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact kword (b := 48) (len := 8) (x := la hrkDevice + 4#64) rfl (by decide) (BitVec.add_zero _) he.slot rfl
    · exact kword (b := 48) (len := 8) (x := sa mi 24) rfl (by decide) (sa_add (n := 48) (j := 24) (by decide))
        he.err rfl
    · exact kword (b := 48) (len := 8) (x := sa mi 48) rfl (by decide) (BitVec.add_zero _) he.cap rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The descriptor's place is not null.
    have h0 := and64.symm.trans (of_decide_eq_true (eq64.symm.trans h.2.1.1))
    have h0' : la hrkDevice + 4#64 = 0#64 := (BitVec.add_zero _).symm.trans h0
    have hn := (hB.st (la hrkDevice, 8) (by simp [hrkWrites, getrandomStatics, hrkDevice])).2.1
    unfold NoWrap at hn
    have h3 := congrArg BitVec.toNat h0'
    rw [toNat_add_of_lt (by simp only at hn; omega)] at h3
    exact absurd h3 (by simp)
  -- The writes.
  have hrun1 : Run rt σ0 σ0 (fun p ↦ ((rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 176) ∨
      ((rspOf mi).toNat - 48 ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 40)) st.data st1.data := by
    refine run_of he hS' hrun0 hk (fun p hp ↦ hs p fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hp ?_) (fun p hp ↦ ?_)
      (hB.os_same hs fun p ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hB.os_scr (hB.scr ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h5 h6
      · rw [sa_nat hB hS'] at h5 h6
        exact .inl (by omega)
      · rw [sa_nat hB (by omega)] at h5 h6
        exact .inr (by omega)
    · refine hp.imp id fun hp ↦ .inl ?_
      rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega), sa_nat hB (by omega)]
      omega
    · rw [scratch_iff h1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h5 h6
      · rw [sa_nat hB hS'] at h5 h6
        omega
      · rw [sa_nat hB (by omega)] at h5 h6
        omega
  have wr : ∀ (o n : Nat) (v : Sym) (x : Nat), o + n ≤ 472 →
      (∀ i < n, findWrite 0 (o + i) wEntry.S1.mem = some (v, i)) →
      (v.eval (env mi st.data (Host.addrOf (k + 84)).toBitVec)).toNat = x → x < 256 ^ n →
      WordAt st1.data.dmem (sa mi (640 - o)) n x := fun o n v x ho hw hv hx ↦ by
    have := word_written h.1 (r := 0) (o := o) (n := n) (b := sa mi 640) (sz := 472) rfl ho hw (by rw [hv]; exact hx)
    rwa [hv, sa_add (by omega)] at this
  have lt8 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have o1 := wr 392 8 (.lit 1881195675648) 1881195675648 (by decide) (by decide +kernel) rfl (by decide)
  have o2 := wr 400 8 (.lit 1) 1 (by decide) (by decide +kernel) rfl (by decide)
  have hret : WordAt st1.data.dmem (sa mi (640 - 464)) 8 (retOf st.data).toBitVec.toNat := by
    have hrsp : rspOf st.data = sa mi 176 := he.rsp
    have hw : WordAt st.data.dmem (sa mi 176) 8 (retOf st.data).toBitVec.toNat := by
      rw [← hrsp]
      refine wordAt_ret fun i hi ↦ ?_
      rw [hrsp]
      exact he.run.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by omega)).2)
        (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by omega)).2)
    refine sa_word hB he.run hrun1 (by omega) (by decide) hw fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 176) (i := i) (by omega) (by omega)).1] at hx
    omega
  refine body_bad he hS hb hp h.2.2 ⟨hrun1.mono fun p hp ↦ hp.imp id fun hp ↦ .inl (by
      rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega), sa_nat hB (by omega)]
      omega), ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_, h.1.regs .r12 _ rfl, h.1.regs .r13 _ rfl⟩
    (.of h.1 rfl) (.of h.1 rfl) (.of h.1 rfl)
    (.of h.1 rfl)
  · exact ⟨(h.1.regs .rsp _ rfl).trans (sa_add (n := 640) (j := 8) (by decide)),
      (h.1.regs .rbp _ rfl).trans (sa_add (n := 640) (j := 456) (by decide)),
      (h.1.regs .rbx _ rfl).trans (BitVec.add_zero _),
      (h.1.regs .r14 _ rfl).trans (sa_add (n := 48) (j := 24) (by decide)),
      (h.1.regs .r15 _ rfl).trans (BitVec.add_zero _), h.1.df.trans he.df⟩
  · simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact wr 432 8 (.reg .rbx) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 440 8 (.reg .r14) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 448 8 (.reg .r15) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 456 8 (.reg .rbp) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact hret
  · have s1 : ∀ {o n v : Nat}, o + n ≤ 8 → v < 256 ^ n →
        (∀ i < n, 1881195675648 / 256 ^ (o + i) % 256 = v / 256 ^ i % 256) →
        WordAt st1.data.dmem (sa mi (640 - 392 - o)) n v := fun ho hv h ↦ by
      have := sub_word o1 ho hv h
      rwa [sa_add (by omega)] at this
    have s2 : ∀ {o n v : Nat}, o + n ≤ 8 → v < 256 ^ n → (∀ i < n, 1 / 256 ^ (o + i) % 256 = v / 256 ^ i % 256) →
        WordAt st1.data.dmem (sa mi (640 - 400 - o)) n v := fun ho hv h ↦ by
      have := sub_word o2 ho hv h
      rwa [sa_add (by omega)] at this
    simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wr 8 8 (.lit 7021803615734293551) _ (by decide) (by decide +kernel) rfl (by decide)
    · exact wr 16 4 (.lit 1836016750) _ (by decide) (by decide +kernel) rfl (by decide)
    · exact wr 20 1 (.lit 0) 0 (by decide) (by decide +kernel) rfl (by decide)
    · exact s1 (o := 0) (n := 4) (v := 0) (by decide) (by decide) (by decide)
    · exact s1 (o := 4) (n := 4) (v := 438) (by decide) (by decide) (by decide)
    · exact s2 (o := 0) (n := 1) (v := 1) (by decide) (by decide) (by decide)
    · exact s2 (o := 1) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 2) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 3) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 4) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 5) (n := 1) (v := 0) (by decide) (by decide) (by decide)
  · refine sa_word hB he.run hrun1 (by omega) (by decide) he.err0 fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 24) (i := i) (by omega) (by omega)).1] at hx
    omega
  · refine sa_word hB he.run hrun1 (by omega) (by decide) he.word fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 136) (i := i) (by omega) (by omega)).1] at hx
    omega

end

end Dev

namespace Init

open ProverX64V3Clmul.Isa.ErrorError (code jumpTargets)

section
variable [Host] {V : Seen} {rt : Runtime} {S S0 : Nat} {σ : RtState} {st0 : MachineData} {e : BitVec 64} {k kd : Nat}

/-- **`OnceLock<File>::initialize` for `DEVICE` with these bytes**: it returns an error. -/
theorem init_bad (hS : 720 + S0 ≤ S) (hb : BadMask st0.dmem) (hp : NativeRustcX64.Placed code k) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hO : OnceCallStateSpec rt (544 + S0)) {st : MachineState} (h0 : st.data = st0) (hpc : st.pc = Host.addrOf (k + 0))
    (hB : Base rt S σ st.data) (hdev : WordAt st.data.dmem (la hrkDevice) 4 3) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st0 ∧ rspOf st'.data = rspOf st0 + 8#64 ∧ Post V e rt S σ st0 st'.data ∧ reg st'.data .rax ≠ 0#64) st := by
  subst h0
  have hof : onceFrame = 112 := rfl
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  refine to_once (by omega) hp hpc hB hdev fun st1 hpc1 hret1 h ↦ ?_
  have hcl := hO (fun _ ↦ False) σ (Kraken.label! hrkDeviceClosure) (fun m ↦ m = st1.data)
    (fun _ m1 m2 ↦ Dev.Post V e rt S σ st.data m1 m2 ∧ WordAt m2.dmem (sa st.data 136) 4 2) (by
      rintro _ rfl m1 hc
      have hpre := (to_closure hB (by omega) h hc).1
      exact (Dev.dev_bad (V := V) (e := e) (st := ⟨m1, _⟩) (by omega) hb hpd rfl hpre).mono fun st2 ⟨a1, a2, a3, a4⟩ ↦
        .inl ⟨a1, a2, closure_ret hB (by omega) h hc a3, a3, a4⟩)
  have hrun := hcl st1.data ⟨rfl, once_pre hB (by omega) h⟩
  rw [← hpc1] at hrun
  refine Eventually.bind hrun fun st2 hx ↦ ?_
  obtain ⟨hpc2, hrsp2, hpost'⟩ := hx.resolve_right id
  -- `Once::call` leaves the closure's word `2` at `DEVICE`.
  have hd2 : WordAt st2.data.dmem (la hrkDevice) 4 2 := by
    obtain ⟨m1, m2, w, -, hret, ⟨-, h2⟩, -, hdw, -⟩ := hpost'.2.2.1 (by rw [h.rdi]; exact h.dev)
    have hrm : rspOf st1.data = sa st.data 64 := h.rsp
    have hst : onceStateAt st1.data = sa st.data 136 := by
      unfold onceStateAt
      rw [hrm]
      exact sa_sub (a := 64) (b := 72)
    have hw := hret.2.2.2.1
    rw [hst] at hw
    have e2 : w = 2 := hw.2.symm.trans h2.2
    rw [h.rdi, e2] at hdw
    exact hdw
  have hpost : OnceStatePost rt (544 + S0) σ (fun _ m1 m2 ↦ Dev.Post V e rt S σ st.data m1 m2) st1.data st2.data := by
    refine ⟨hpost'.1, hpost'.2.1, fun h3 ↦ ?_, hpost'.2.2.2.1, hpost'.2.2.2.2⟩
    obtain ⟨m1, m2, w, a1, a2, a3, a4⟩ := hpost'.2.2.1 h3
    exact ⟨m1, m2, w, a1, a2, a3.1, a4⟩
  obtain ⟨⟨σ', hr⟩, hbx, hbp, hra, v, hv, hdv⟩ := after_once hB (by omega) (by omega) h hpost
  have hsv := hpost.1
  -- The return.
  have hfn : NoWrap (sa st.data 64) 72 := by
    unfold NoWrap
    rw [sa_nat hB (by omega)]
    omega
  generalize hE : Env.ofMachine st2.data [(sa st.data 64, 72)] (fun _ ↦ 0) 0 = E
  have hwf : E.WFRo := by
    subst hE
    refine wfRo_split [(sa st.data 64, 72)] [] rfl rfl (fun r hm ↦ ?_) (List.pairwise_singleton _ _)
      fun _ _ _ hr ↦ nomatch hr
    rw [List.append_nil, List.mem_singleton] at hm
    subst hm
    exact ⟨fun i hi ↦ hr.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by simp only at hi; omega)).2)
      (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by simp only at hi; omega)).2), hfn⟩
  have hbase : E.base 0 = sa st.data 64 := by rw [← hE]; rfl
  have hrsp1 : rspOf st1.data = sa st.data 64 := h.rsp
  have hm0 : Match E backS st2.data := by
    subst hE
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ (labels := []) trivial (bounds := []) trivial
      (aliases := []) trivial
    · exact hrsp2.trans (by rw [hrsp1]; rfl)
    · exact ((hsv.1 .rbp rfl).trans h.rbp).trans (sa_add (n := 64) (j := 56) (by decide)).symm
  refine walk_run hp wBack hwf (fun lf hlf ↦ ?_) (hpc2.trans hret1) hm0 [] (fun lf hlf ↦ ?_)
    fun lf hlf st3 h3 _ _ ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · rfl
  have hd3 : st3.data.dmem = st2.data.dmem := (h3.1.dmem_eq_ro hwf rfl).trans (by rw [← hE]; rfl)
  have ld : ∀ (o : Nat) (x : BitVec 64), o ≤ 64 → WordAt st2.data.dmem (sa st.data (64 - o)) 8 x.toNat →
      (Sym.load 0 o 8).eval E = x := fun o x ho hw ↦ by
    have hw' : WordAt E.mem0 (sa st.data (64 - o)) 8 x.toNat := by
      rw [← hE]
      exact hw
    exact load_reg (by rw [hbase, sa_add ho]) hw'
  have kp : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st3.data r = reg st.data r := fun r hm ↦ by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> rfl
    have h4 : reg st3.data r = reg st2.data r := by
      have he : ∀ r, E.regs r = reg st2.data r := fun r ↦ by rw [← hE]; rfl
      rw [← he]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact h3.1.regs .r12 _ rfl
      · exact h3.1.regs .r13 _ rfl
      · exact h3.1.regs .r14 _ rfl
      · exact h3.1.regs .r15 _ rfl
    exact h4.trans ((hsv.1 r hc).trans (h.keep r hm))
  refine .done _ ⟨?_, ?_, ⟨⟨σ', hr.congr hd3⟩, fun r hm ↦ ?_,
    h3.1.df.trans (by rw [← hE]; exact hpost.2.1), ?_⟩, ?_⟩
  · have hpc3 : st3.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval E) := h3.2.2
    rw [hpc3, ld 64 _ (by decide) hra]
    exact Int64.ofBitVec_toBitVec _
  · refine (h3.1.regs .rsp _ rfl).trans ?_
    show E.base 0 + BitVec.ofNat 64 72 = _
    rw [hbase]
    show rspOf st.data - 64#64 + 72#64 = _
    bv_omega
  · rcases List.mem_cons.mp (calleeSaved_mem hm) with rfl | hm
    · exact (h3.1.regs .rbx _ rfl).trans (ld 48 _ (by decide) hbx)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h3.1.regs .rbp _ rfl).trans (ld 56 _ (by decide) hbp)
    · exact kp r hm
  · rw [hd3, show reg st3.data .rax = v from (h3.1.regs .rax _ rfl).trans (ld 40 v (by decide) hv)]
    exact hdv
  · rw [show reg st3.data .rax = v from (h3.1.regs .rax _ rfl).trans (ld 40 v (by decide) hv)]
    refine (hdv.resolve_left fun h0 ↦ ?_).1
    exact absurd (h0.2.2.symm.trans hd2.2) (by decide)

end

end Init

namespace Main

open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys (code jumpTargets)

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {m0 : MachineData} {k kn kd kc : Nat}

/-- **The way to `/dev/urandom` with these bytes** ends at `unwrap_failed`. -/
theorem urandom_bad (he : Entry rt S σ0 m0) (hS : 832 + S0 ≤ S) (hb : BadCall m0.dmem) (hp : NativeRustcX64.Placed code k) (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hO : OnceCallStateSpec rt (544 + S0)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 112)) (hM : Mid rt S σ0 m0 σ st.data)
    (h3 : WordAt st.data.dmem (la hrkDevice) 4 3) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! unwrapFailedLabel) st := by
  have hS1 : 112 ≤ S := by omega
  refine mwalk he hS1 hp hM.toBody none (fun _ h ↦ nomatch h) w112b 117 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
    trivial (known_word rfl (by decide) h3) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hc := called_of he hS1 hM.toBody h.1 hk hs rfl rfl
  have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
  have hb1 : Base rt (S - 112) σ st1.data := he.toBase.step
    (hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)) (fun _ hp ↦ he.wr hp) (j := 112) hc.rsp (by omega)
    (by decide) hc.df
  have hd1 : WordAt st1.data.dmem (la hrkDevice) 4 3 :=
    stat_word he hM.run hc.run Init.dev_mem (by simp) (fun i hi hx ↦
      (he.stat_ok ⟨_, Init.dev_mem, inRange_at (he.st _ Init.dev_mem).2.1 (by simp only; omega)⟩).2.2
        (he.scr (low_scratch he.rt.1.1 hx))) h3
  have hbm : BadMask st1.data.dmem := hb.2.2.keep he.toBase (hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)) fun _ hp ↦ he.wr hp
  let V : Seen := ⟨fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True⟩
  refine (Init.init_bad (V := V) (e := 0#64) (by omega) hbm hpn hpd hO rfl (h.2.2.1.trans (hpn.label (j := 0) rfl)) hb1 hd1).bind fun st2 ⟨hpc2, hrsp2, hpost, hne⟩ ↦ ?_
  obtain ⟨σ', hB2, -, -, -⟩ := init_back he hS hM hc hpost hrsp2
  refine mwalk he hS1 hp hB2 none (fun _ h ↦ nomatch h) w117 0 [(0, 0, 64)] rfl rfl (hpc2.trans h.2.2.2) (body_ok hB2) trivial (fun _ h ↦ nomatch h) fun lf hlf st3 h4 hk4 hs4 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd (and64.symm.trans (of_decide_eq_true (eq64.symm.trans h4.2.1.1))) hne
  · refine mwalk he hS1 hp (leaf_body he hS1 hB2 h4.1 hk4 hs4 rfl rfl) none (fun _ h ↦ nomatch h) w194 202 [(0, 0, 64)] rfl rfl h4.2.2 (body_ok (leaf_body he hS1 hB2 h4.1 hk4 hs4 rfl rfl)) trivial
      (fun _ h ↦ nomatch h) fun lf hlf st5 h5 _ _ ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact .done _ h5.2.2.1

end

end Main

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {k kn kd kc : Nat}

open Main in
/-- **`hashmap_random_keys` gives up**: from each state of its precondition with `BadCall` it comes to `unwrap_failed`. -/
theorem leaf_bad (hS : 832 ≤ S) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k) (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) {st : MachineState}
    (h0 : st.pc = Kraken.label! hashmapRandomKeysLabel) (hm : LeafPre rt S σ0 st.data) (hb : BadCall st.data.dmem) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! unwrapFailedLabel) st := by
  have hS1 : 112 ≤ S := by omega
  have he : Entry rt S σ0 st.data := ⟨Base.of_pre hm, hm.2.2.1.1⟩
  have hO : OnceCallStateSpec rt (544 + 0) := OnceWalk.onceCallState_spec hpc
  have h1 := he.rt.1.1
  have hf := fr_toNat he.rt hS1
  have hr0 : Run rt σ0 σ0 (Wr S st.data) st.data st.data := Run.refl he.rt
  have hwf := run_wf (ex := none) (ret := (Host.addrOf (k + 0)).toBitVec) he hS1 hr0 fun _ h ↦ nomatch h
  have hal : ((Sym.bin .and .W64 (.ptr 0 40) (.lit 15)).eval
      (envAt st.data st.data (Host.addrOf (k + 0)).toBitVec none)).toNat < 1 := by
    have h : (Sym.bin .and .W64 (.ptr 0 40) (.lit 15)).eval
        (envAt st.data st.data (Host.addrOf (k + 0)).toBitVec none) = (fr st.data + BitVec.ofNat 64 40) &&& 15#64 := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [h, BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, toNat_add_of_lt (by have := he.rt.1.2.1; omega), hf]
    have := he.img.1
    omega
  refine walk_run hp wEntry hwf (rets_ok (j := 0) rfl rfl) (h0.trans (hp.label (j := 0) rfl))
    (run_match he hr0 (regs := [(.rsp, .ptr 0 112)]) (bd := [(.bin .and .W64 (.ptr 0 40) (.lit 15), 1)]) (kn := [])
      ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ ⟨hal, trivial⟩ fun _ h ↦ nomatch h) [(0, 0, 112)] (fun lf hlf ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨hM, -⟩ := entry_mid he hS1 h.1 hk hs rfl rfl rfl rfl (by decide +kernel)
    have hs' : SameOutside st.data.dmem st1.data.dmem (scratch st.data S) := fun p hp ↦ hs p fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hp (by
      rw [List.mem_singleton] at hq
      subst hq
      cases hb
      rw [scratch_iff h1]
      simp only at h5 h6
      omega)
    refine urandom_bad he (S0 := 0) (by omega) hb hp hpn hpd hO h.2.2 hM (hb.2.1.of_off hs' fun i hi hx ↦ ?_)
    exact (he.stat_ok ⟨_, Init.dev_mem, inRange_at (he.st _ Init.dev_mem).2.1 (by simp only; omega)⟩).2.2 (he.scr hx)
  · -- the mark of `getrandom` is `0`
    exfalso
    have hl : (envAt st.data st.data (Host.addrOf (k + 0)).toBitVec none).load 1 0 1 = BitVec.ofNat 64 0 := load_word (BitVec.add_zero _) hb.1
    have h0 := of_decide_eq_false (zero8.symm.trans h.2.1.1)
    simp only [Sym.eval, UnOp.apply, hl] at h0
    exact h0 (by decide)

end

end

#guard_axioms leaf_bad

end ProverAsm.Runtime.Hrk
