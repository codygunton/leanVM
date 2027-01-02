module

public import ProverAsm.Witness.StopRun
public import ProverAsm.Runtime.X64.PoolInit.Init
public import ProverAsm.Runtime.X64.PoolInit.Closure
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
import ProverAsm.Runtime.X64.OnceMoves
import ProverAsm.Heavy

/-!
# `POOL`'s setup where the heap is full (x86-64)

`pool_full`: with a full heap of the model library and two threads in `TOPOLOGY`, the pinned setup calls `Once::call` and its closure, whose first call is `malloc(48)` for the workers. That fails, and the run is at `raw_vec::handle_error`.
Up to there each step writes only the call's stack and the `Once` word (`WP`). **The run stops at its first allocation**: it shows nothing about a run that completes the setup.
-/

namespace ProverAsm.Witness.StopPool

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.StopFull ProverAsm.Runtime.OnceWalk ProverAsm.Witness.StopRun
open ProverX64V3Clmul.Runtime (RtPre.of_push)
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff scratch_iff stackOk_mapped inRange_num toNat_add_of_lt)

@[expose] public section

/-- The code of the setup, and of its closure. -/
abbrev codeE : List Directive := ProverX64V3Clmul.Pool.ParallelPoolClosure0.code
abbrev codeL : List Directive := ProverX64V3Clmul.Pool.ParallelPoolClosure02.code

/-- What the setup writes before the first allocation: its stack, with the return address, and the `Once` word. -/
def WP [Host] (Sc : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratchRet m0 (initStack Sc) p ∨ InRange (addrOf poolLabel + 8#64) 4 p

/-- The setup's entry, with `POOL` read only. -/
def pS : SState := (initRo [1] [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]).withKnownBytes 1 8 4 (.lit 3)

end

set_option Elab.async false

sym_walk pI := run codeE ProverX64V3Clmul.Pool.ParallelPoolClosure0.jumpTargets [] 0 pS
sym_walk c20 := run codeL ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [664] 0 (entryS (.lit 2) (.lit 0))
sym_walk c11 := run codeL ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [664] 0 (entryS (.lit 1) (.lit 1))
sym_walk c02 := run codeL ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [664] 0 (entryS (.lit 0) (.lit 2))
sym_walk cF := run codeL ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [] 35 (init [744] [(.rsp, .ptr 0 8), (.rax, .lit 0)])

public section
section Run
variable [Host] {k k' : Nat} {rt : Runtime} {Sc T off : Nat} {σ : RtState} {tb c P : BitVec 64} {m0 m m1 : MachineData}

/-- **From the setup's entry to `Once::call`.** -/
theorem to_onceP (hp : NativeRustcX64.Placed codeE k) (h : Entry rt Sc σ T tb m0) :
    Eventually (OnlyW (WP Sc m0)) (fun st ↦ st.pc = Kraken.label! onceCallLabel ∧ AtOnce m0 st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hrt, -, -, hfresh, -, -, hmap, hnw, hoff, -, -, -, -, -, hdf, -, -, -, -, -, -, -⟩ := h
  have hR := r0 hrt
  have hB := ib_toNat hrt
  have hBs : ∀ q, InRange (ib m0) 56 q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := (ib_in0 hrt (Nat.le_refl _)).1 hq; omega)
  have hBnw : NoWrap (ib m0) 56 := by unfold NoWrap; rw [hB]; omega
  let env : Env := { Env.ofMachine m0 [(ib m0, 56), (addrOf poolLabel, 16)] (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec with roRegions := [1] }
  have hwf' : env.WF := by
    refine Env.wf_of (env := env) ⟨⟨fun i hi ↦ ?_, hBnw⟩, ⟨hmap, hnw⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · have hi' : i < 56 := hi
      exact (istack_mine hrt (hBs _ (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi' (by omega)))).1
    · show Apart (ib m0) 56 (addrOf poolLabel) 16
      exact apart_of_inRange (by decide) (by decide) hBnw hnw fun q hq hq' ↦ hoff q hq' (hBs q hq)
  have hwf := hwf'.toWFRo
  have hm : Match env pS m0 := by
    have hb : Match env (initRo [1] [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]) m0 := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      show rspOf m0 = ib m0 + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 by decide, BitVec.sub_add_cancel]
    exact hb.withKnownBytes (known_word (x := 3) hfresh (by decide) rfl)
  refine walkE0 hp pI hwf (fun p hw ↦ ?_) (fun lf hlf ↦ ?_) rfl hm fun lf hlf st hh ↦ ?_
  · obtain ⟨r, b, n, hreg, hnr, i, hi, rfl⟩ := hw
    rcases r with _ | _ | r
    · cases hreg
      exact .inl (hBs _ (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (Nat.lt_trans hi (by decide))))
    · exact absurd (List.mem_singleton_self _) hnr
    · exact nomatch hreg
  · rw [List.mem_singleton] at hlf
    subst hlf
    rfl
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm' : Match env pI.S0 st.data := hh.1
  have hb0 : env.regions[0]? = some (ib m0, 56) := rfl
  have hso := same_of_covers hm' hwf (L := [(0, 0, 48)]) (by decide +kernel)
  refine .done _ ⟨hh.2.2.1, (hm'.regs .rsp (.ptr 0 0) rfl).trans (ptr0_eval env 0),
    (hm'.regs .rdi (.bin .add .W64 (.label poolLabel) (.lit 8)) rfl).trans (add_apply _ _), hm'.regs .rsi (.ptr 0 24) rfl, hm'.regs .rdx (.label poolOnceVtableLabel) rfl, hm'.kept_ro hwf,
    fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_, ?_, ?_, fun r hr ↦ hm'.regs _ (.reg r) (by cases r <;> first | (cases hr; done) | rfl), hm'.df.trans hdf,
    hole_walk hm' hwf rfl⟩
  · simp only [List.mem_singleton] at hx
    subst hx
    have hin' : InRange (ib m0 + BitVec.ofNat 64 0) 48 q := hin
    rwa [BitVec.add_zero] at hin'
  · exact wordAt_leaf hm' (v := .ptr 0 32) hb0 (by decide) (by decide) (BitVec.isLt _) (ofNat_toNat64 _).symm (by decide +kernel)
  · exact wordAt_leaf hm' (v := .label poolLabel) hb0 (by decide) (by decide) (BitVec.isLt _) (ofNat_toNat64 _).symm (by decide +kernel)

/-- **From the setup's entry to its closure**, which `Once::call` calls. -/
theorem to_closureP {ko : Nat} (hp : NativeRustcX64.Placed codeE k) (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (h : Entry rt Sc σ T tb m0) :
    Eventually (OnlyW (WP Sc m0)) (fun st ↦ st.pc = Kraken.label! poolOnceClosureLabel ∧ OnceKept Sc σ (ib m0 + BitVec.ofNat 64 32) m0 st.data ∧
      ClosurePre rt Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) T st.data ∧
      (st.data.regs.get64 .r13).toNat ≤ (rspOf m0).toNat) ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine (to_onceP hp h).bindR fun st1 ⟨hpc1, a⟩ ↦ ?_
  obtain ⟨hrt, -, -, hw3, ⟨hvt, hvnw, hvoff⟩, -, -, hnw, hoff, hgot, -, -, hpOwn, -, -, hal, herr, herrOff, -, -, -, -⟩ := id h
  have hR := r0 hrt
  have hrm : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, ib_toNat hrt]
  have hpreO : RtPre rt (Sc + 736 + onceFrame) σ st1.data := RtPre.of_push (j := 48) hrt a.rsp a.kept a.same
  -- `Once::call`'s stack is the setup's
  have hsr : ∀ q, scratchRet st1.data (Sc + 736 + onceFrame) q → scratchRet m0 (initStack Sc) q := fun q hq ↦ by
    rw [onceStack_eq, scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm] at hq
    exact (isr_iff hrt).2 ⟨nums_o hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.add_le_add_right (Nat.sub_le _ _) 8)⟩
  have hB : ∀ q, InRange (ib m0) 48 q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := (ib_in0 hrt (by decide)).1 hq; omega)
  have hW : ∀ q, InRange (addrOf poolLabel + 8#64) 4 q → InRange (addrOf poolLabel) 16 q := fun q hq ↦
    static_in (word_in hq)
  have hw3' : WordAt st1.data.dmem (reg st1.data .rdi) 4 3 := by
    rw [a.rdi]
    exact hw3.of_agree fun i hi ↦ a.same _ fun hq ↦ hoff _ (hW _ (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (by omega))) (hB _ hq)
  have hwnw : NoWrap (reg st1.data .rdi) 4 := by
    rw [a.rdi]
    unfold NoWrap at hnw ⊢
    rw [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega)]
    omega
  have hwg : GotApart (reg st1.data .rdi) 4 := by
    rw [a.rdi]; exact fun l hl i hi hq ↦ hgot l hl i hi (hW _ hq)
  have hwerr : Apart (reg st1.data .rdi) 4 (gotAddr "__errno_location") 8 := by
    rw [a.rdi]
    unfold NoWrap at hnw
    unfold Apart at herrOff ⊢
    rw [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega)]
    omega
  have hvt' : WordAt st1.data.dmem (reg st1.data .rdx + 32#64) 8
      (Kraken.label! poolOnceClosureLabel).toBitVec.toNat := by
    rw [a.rdx]
    exact hvt.of_agree fun i hi ↦ a.same _ fun hq ↦ (hvoff _ (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (by omega))).1 (hB _ hq)
  have hpre : OncePre rt (Sc + 736) σ (Kraken.label! poolOnceClosureLabel) st1.data := by
    refine ⟨hpreO, a.df, by omega, .inl hw3', hwnw, fun q hq ↦ ?_, hwg, hvt', by rw [a.rdx]; exact hvnw, fun q hq ↦ ?_, herr.frame a.kept hsr, hwerr⟩
    · rw [a.rdi] at hq
      exact ⟨hpOwn q (word_in hq), fun hs ↦ hoff q (hW q hq) (hsr q hs)⟩
    · rw [a.rdx] at hq
      exact ⟨fun hs ↦ (hvoff q hq).1 (hsr q hs), fun hq' ↦ (hvoff q hq).2.2 (by rwa [a.rdi] at hq')⟩
  obtain ⟨hwf, hm0⟩ := entry_match hpre hw3' rfl (Host.addrOf (ko + 77)).toBitVec
  refine walkE0 ho entry3_eq hwf (fun p hw ↦ ?_) (fun lf hlf ↦ ?_) (hpc1.trans (entry_pc ho)) hm0 fun lf hlf st2 hl ↦ ?_
  · obtain ⟨r, b, n, hreg, hnr, i, hi, hpi⟩ := hw
    rcases r with _ | _ | _ | _ | _ | r
    · cases hreg
      refine .inl (hsr _ ?_)
      subst hpi
      have := hpreO.1
      have e : (rspOf st1.data - 112#64).toNat = (rspOf st1.data).toNat - 112 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 112) (by omega)
      rw [scratchRet_iff this.1 this.2.1, toNat_add_of_lt (by rw [e]; omega), e]
      unfold onceFrame
      omega
    · cases hreg
      subst hpi
      exact .inr (a.rdi ▸ ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (by omega))
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact nomatch hreg
  · rw [List.mem_singleton] at hlf
    subst hlf
    exact rfl
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hmt, -, hpc, -⟩ := hl
  have hcb := (callback hpre hw3' hmt).1
  exact .done _ ⟨hpc.trans (Int64.ofBitVec_toBitVec _), once_kept h a hcb, closure_pre h a hcb, by
    rw [show st2.data.regs.get64 .r13 = _ from hmt.regs .r13 (.ptr 0 48) once_r13]
    show (rspOf st1.data - 112#64 + 48#64).toNat ≤ _
    have e : (rspOf st1.data - 112#64).toNat = (rspOf st1.data).toNat - 112 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 112) (by omega)
    rw [toNat_add_of_lt (by omega), e]
    omega⟩

/-- **From the closure's entry to `malloc`**, with two threads. -/
theorem to_mallocP {kc : Nat} {Wr : BitVec 64 → Prop} (hp : NativeRustcX64.Placed codeL kc) (h : ClosurePre rt Sc σ c P 2 m) (hP : P ≠ 0) (hW : ∀ q, scratchRet m (Sc + 736) q → Wr q) (hc : ∀ q, InRange c 8 q → Wr q) :
    Eventually (OnlyW Wr) (fun st ↦ st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (kc + 35) ∧ rspOf st.data = fb m ∧ Kept m.dmem st.data.dmem ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13) ⟨m, Host.addrOf (kc + 0)⟩ := by
  obtain ⟨p, q, hwp, hwq, hw0, hT, -⟩ := h.topo
  have hwf := entry_wf (k := kc) h fun _ ↦ P
  have hWr : ∀ x, (entryE kc m c fun _ ↦ P).Wr x → Wr x := fun x hw ↦ by
    obtain ⟨r, b, n, hreg, hnr, i, hi, rfl⟩ := hw
    rcases r with _ | _ | _ | _ | _ | r
    · cases hreg
      exact hW _ (fb_sr0 h.rtp (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (Nat.lt_trans hi (by decide))))
    · cases hreg
      exact hc _ (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (Nat.lt_trans hi (by decide)))
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact absurd (by simp) hnr
    · exact nomatch hreg
  have go : ∀ {a b : Sym} {S0 S1 : SState} {cs : List (SBool × Bool)}, run codeL ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [664] 0 (entryS a b) =
      some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 0) (.var 0)) (.lit 0), true)], S0, .at 664⟩, ⟨cs, S1, .call "malloc" 35⟩] → S1.reg .rsp = some (.ptr 0 0) → S1.reg .r13 = some (.reg .r13) →
      Match (entryE kc m c fun _ ↦ P) (entryS a b) m → Eventually (OnlyW Wr) (fun st ↦ st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (kc + 35) ∧ rspOf st.data = fb m ∧ Kept m.dmem st.data.dmem ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13) ⟨m, Host.addrOf (kc + 0)⟩ :=
    fun {a b S0 S1 cs} hw hs h13 hm ↦ by
    refine walkE0 hp hw hwf hWr (fun lf hlf ↦ ?_) rfl hm fun lf hlf st hh ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · exact trivial
      · exact rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      · exact absurd (zero_of_test hh.2.1.1) hP
      · exact .done _ ⟨hh.2.2.1, hh.2.2.2, (hh.1.regs _ _ hs).trans (ptr0_eval _ 0), hh.1.kept_ro hwf, hh.1.regs _ _ h13⟩
  have hpq : (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go c20 rfl rfl (ProverAsm.Runtime.X64.PoolInit.entry_match h rfl (v := fun _ ↦ P) rfl rfl hwp hwq hw0)
  · exact go c11 rfl rfl (ProverAsm.Runtime.X64.PoolInit.entry_match h rfl (v := fun _ ↦ P) rfl rfl hwp hwq hw0)
  · exact go c02 rfl rfl (ProverAsm.Runtime.X64.PoolInit.entry_match h rfl (v := fun _ ↦ P) rfl rfl hwp hwq hw0)

/-- The 64 bytes below the closure's frame are in its stack. -/
private theorem below_fb (h : RtPre rt (Sc + 736) σ m) (hSc : 64 ≤ Sc) {q : BitVec 64} (hq : InRange (fb m - 64#64) 64 q) : scratchRet m (Sc + 736) q := by
  have h1 := h.1.1
  have h2 := fb_toNat h
  have h3 : (fb m - 64#64).toNat = (fb m).toNat - 64 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 64) (by omega)
  have h4 := (inRange_num h3 (by omega)).1 hq
  exact (sr_iff h).2 ⟨by omega, by omega⟩

/-- **The setup at its first `malloc`**: what its code needs of the state after the call. -/
def AtFirst (rt : Runtime) (Sc : Nat) (σ : RtState) (kc : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (kc + 35) ∧ ∃ (m1 : MachineData) (c P : BitVec 64), ClosurePre rt Sc σ c P 2 m1 ∧ rspOf st.data = fb m1 ∧ Kept m1.dmem st.data.dmem ∧
    (st.data.regs.get64 .r13).toNat ≤ (rspOf m0).toNat ∧ ∀ q, scratchRet m1 (Sc + 736) q → WP Sc m0 q

/-- **From the setup's entry to its first `malloc`.** -/
theorem to_firstP {kc ko : Nat} (hp : NativeRustcX64.Placed codeE k) (hp' : NativeRustcX64.Placed codeL kc) (hq : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hP : addrOf poolLabel ≠ 0) (h : Entry rt Sc σ 2 tb m0) :
    Eventually (OnlyW (WP Sc m0)) (fun st ↦ AtFirst rt Sc σ kc m0 st ∧ SameOutside m0.dmem st.data.dmem (WP Sc m0)) ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine (sameW (to_closureP hp hq h)).bindR fun st1 ⟨⟨hpc1, hk, hc, h13⟩, hs1⟩ ↦ ?_
  have hW : ∀ q, scratchRet st1.data (Sc + 736) q → WP Sc m0 q := fun q hq ↦ .inl (hk.stack q hq)
  have hR := r0 h.rtp
  have hcW : ∀ q, InRange (ib m0 + BitVec.ofNat 64 32) 8 q → WP Sc m0 q := fun q hq ↦
    .inl ((isr_iff h.rtp).2 (by have := (ib_in h.rtp (by decide) (by decide)).1 hq; omega))
  obtain ⟨d1, q1⟩ := st1
  simp only at hpc1
  rw [hpc1, show Kraken.label! poolOnceClosureLabel = Host.addrOf (kc + 0) from hp'.label (j := 0) rfl]
  exact (sameW (to_mallocP hp' hc hP hW hcW)).bindR fun st2 ⟨⟨hpc2, hret2, hsp2, hk2, h13b⟩, hs2⟩ ↦
    .done _ ⟨⟨hpc2, hret2, d1, _, _, hc, hsp2, hk2, (congrArg BitVec.toNat h13b).trans_le h13, hW⟩, fun p hp ↦ (hs2 p hp).trans (hs1 p hp)⟩

/-- **From the return of a refused first `malloc` to `raw_vec::handle_error`.** -/
theorem from_refusedP {kc : Nat} {st st3 : MachineState} (hp' : NativeRustcX64.Placed codeL kc) (hSc : 64 ≤ Sc) (h : AtFirst rt Sc σ kc m0 st) (hpc3 : st3.pc = retOf st.data) (hsp3 : rspOf st3.data = rspOf st.data + 8#64)
    (hd3 : st3.data.dmem = st.data.dmem) (ha3 : st3.data.regs.get64 .rax = 0#64) (h13c : st3.data.regs.get64 .r13 = st.data.regs.get64 .r13) :
    Eventually (OnlyW (WP Sc m0)) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 8#64 ∧ (st.data.regs.get64 .r13).toNat ≤ (rspOf m0).toNat ∧
      ∀ p, InRange (rspOf st.data - 64#64) 64 p → WP Sc m0 p) st3 := by
  obtain ⟨-, hret2, d1, _, _, hc, hsp2, hk2, h13, hW⟩ := h
  have hwf := frame_wf hc.rtp (d := st3.data) (fun q _ hq ↦ hd3 ▸ hk2 q hq) (Host.addrOf (kc + 743)).toBitVec
  refine walkE0 hp' cF hwf (fun x hw ↦ ?_) (fun lf hlf ↦ ?_) (hpc3.trans hret2) ?_ fun lf hlf st' hh ↦ ?_
  · obtain ⟨r, b, n, hreg, hnr, i, hi, rfl⟩ := hw
    rcases r with _ | r
    · cases hreg
      exact hW _ (fb_sr0 hc.rtp (ProverAsm.Runtime.X64.PoolInit.inRange_ofNat hi (Nat.lt_trans hi (by decide))))
    · exact nomatch hreg
  · simp only [List.mem_singleton] at hlf
    subst hlf
    rfl
  · refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, ha3, trivial⟩ trivial trivial trivial
    exact (hsp3.trans (congrArg (· + 8#64) hsp2)).trans (rsp8 rfl).symm
  · simp only [List.mem_singleton] at hlf
    subst hlf
    refine .done _ ⟨hh.2.2.1, hh.1.regs .rdi (.lit 8) rfl, by rw [hh.1.regs .r13 (.reg .r13) rfl]; exact (congrArg BitVec.toNat h13c).trans_le h13, fun p hp ↦ hW p ?_⟩
    have h3 : rspOf st'.data = fb d1 := (hh.1.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
    exact below_fb hc.rtp hSc (h3 ▸ hp)

/-- **`POOL`'s setup with a full heap is at `raw_vec::handle_error`** at its first allocation, with its layout's alignment in RDI. Up to there each step writes only `WP`, and the 64 bytes below RSP are in it. -/
theorem pool_full {B kc ko kl : Nat} (hp : NativeRustcX64.Placed codeE k) (hp' : NativeRustcX64.Placed codeL kc) (hq : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hl : NativeRustcX64.Placed lib0 kl) (hP : addrOf poolLabel ≠ 0) (h : Entry (wrt B) Sc σ 2 tb m0) (hf : Full m0.dmem) (hSc : 64 ≤ Sc) :
    Eventually (OnlyW (WP Sc m0)) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 8#64 ∧ (st.data.regs.get64 .r13).toNat ≤ (rspOf m0).toNat ∧
      ∀ p, InRange (rspOf st.data - 64#64) 64 p → WP Sc m0 p) ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨_, hi⟩ := h.rtp.2.1
  have own : ∀ p, σ.own p → ¬ WP Sc m0 p := fun p ho hw ↦ hw.elim (fun hw ↦ h.rtp.2.2.2.1 p hw ho) fun hw ↦ h.pOwn p (word_in hw) ho
  have hfull : ∀ {d : DataMem}, SameOutside m0.dmem d (WP Sc m0) → Full d := fun hs ↦
    ⟨hf.bump.of_agree fun i h8 ↦ hs _ (own _ (hi.ownBump i (by omega))), hf.thr.of_agree fun i h8 ↦ hs _ (own _ (hi.ownThr h8))⟩
  refine (to_firstP hp hp' hq hP h).bindR fun st2 ⟨hA, hs2⟩ ↦ ?_
  obtain ⟨hpc2, -, d1, _, _, hc, hsp2, hk2, -⟩ := id hA
  have hfb := fb_noWrap hc.rtp
  have hmp := fb_mapped hc.rtp fun q _ hq ↦ hk2 q hq
  have s2 : StackOk st2.data 0 := by
    refine ⟨Nat.zero_le _, ?_, fun i hi ↦ ?_⟩
    · rw [hsp2]
      unfold NoWrap at hfb
      omega
    · rw [hsp2, show fb d1 - BitVec.ofNat 64 0 = fb d1 from BitVec.sub_zero _]
      exact hmp i (by omega)
  exact (malloc_full hl (hfull hs2) s2 hpc2 rfl).bindR fun st3 ⟨hpc3, hsp3, hd3, ha3, h13c, _⟩ ↦ from_refusedP hp' hSc hA hpc3 hsp3 hd3 ha3 h13c

end Run

end

#guard_axioms pool_full

end ProverAsm.Witness.StopPool
