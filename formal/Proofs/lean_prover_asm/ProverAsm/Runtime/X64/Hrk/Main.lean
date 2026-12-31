module

public import ProverAsm.Runtime.X64.Hrk.Init
public import ProverAsm.Runtime.X64.Hrk.Rand
public import ProverAsm.Runtime.X64.Hrk.Read
public import ProverAsm.Runtime.X64.OnceRuns
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Hrk.Walks

/-!
# `hashmap_random_keys` meets its contract

`hashmap_random_keys_spec`: from the pinned code of the function and of its five callees and the contracts of the five
functions of the C library it calls (`HrkLibc`), the function returns as `LeafPost` says or is at one of its two real
stops, with the stop's cause (`Stopped`). `hashmap_random_keys_returns`: without such a cause it returns.

Stack: 832 bytes and `S0`, what each function of the C library may use: the function's own 112, `DEVICE`'s
initializer's 64, `Once::call`'s 112, its closure's 464 and `File::open_c`'s 80.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs eventually_tied)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

namespace Main

open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys (code jumpTargets)

public section

variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ0 σ : RtState} {m0 m : MachineData} {e : BitVec 64}
  {k kn kd ko ki : Nat}

/-- The word of a static, as a walk's state names it. -/
theorem known_word {m : MachineData} {ret : BitVec 64} {r n v : Nat} {a : BitVec 64}
    (hb : (envAt m0 m ret none).base r = a) (hv : v < 2 ^ 64) (h : WordAt m.dmem a n v) :
    ∀ w ∈ [(⟨r, 0, n, .lit v⟩ : Write)], ∀ i < w.n,
      m.dmem.get? ((envAt m0 m ret none).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envAt m0 m ret none)) i) := fun w hw ↦ by
  rw [List.mem_singleton] at hw
  subst hw
  have he : ((Sym.lit v).eval (envAt m0 m ret none)).toNat = v := by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hw : WordAt m.dmem (a + BitVec.ofNat 64 0) n ((Sym.lit v).eval (envAt m0 m ret none)).toNat := by
    rw [he, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
    exact h
  show ∀ i < n, m.dmem.get? ((envAt m0 m ret none).base r + _) = _
  rw [hb]
  exact hw.bytes

/-- A static's word through a stretch that does not write it. -/
theorem stat_word (he : Entry rt S σ0 m0) {σ' : RtState} {m m' : MachineData} {W : BitVec 64 → Prop}
    (h0 : Run rt σ0 σ (Wr S m0) m0 m) (hr : Run rt σ σ' W m m') {r : BitVec 64 × Nat} {n v : Nat}
    (hr0 : r ∈ hrkWrites) (hn : n ≤ r.2) (hW : ∀ i < n, ¬ W (r.1 + BitVec.ofNat 64 i))
    (h : WordAt m.dmem r.1 n v) : WordAt m'.dmem r.1 n v :=
  hr.word h (fun i hi ↦
    have hs : Wr S m0 (r.1 + BitVec.ofNat 64 i) := .inr ⟨r, hr0, inRange_at (he.st r hr0).2.1 (by omega)⟩
    h0.not_own (he.wr_map hs) (he.wr_own hs)) hW

/-- **After `DEVICE`'s initializer**: the body's state, and with the file open the caller's registers in place and
the statics valid. -/
theorem init_back (he : Entry rt S σ0 m0) (hS : 832 + S0 ≤ S) (hM : Mid rt S σ0 m0 σ m) {m1 m2 : MachineData}
    (hc : Called rt S σ0 m0 σ m m1) (hp : Init.Post V e rt (S - 112) σ m1 m2) (hrsp : rspOf m2 = rspOf m1 + 8#64) :
    ∃ σ', Body rt S σ0 m0 σ' m2 ∧ SameR m1 m2 ∧ (reg m2 .rax = 0#64 → Mid rt S σ0 m0 σ' m2) ∧
      (reg m2 .rax ≠ 0#64 → PathMaskAt m0.dmem → OpenFailed V e) := by
  obtain ⟨⟨σ', hr⟩, hsv, hdf, hdv⟩ := hp
  have h1 := he.rt.1.1
  have h2 := he.rt.1.2.1
  have hf := fr_toNat he.rt (by omega)
  have hrsp1 : rspOf m1 = fr m0 := hc.rsp
  let W : BitVec 64 → Prop := fun p ↦ Low S m0 p ∨ InRange (la hrkDevice) 8 p ∨ InRange (la hrkOsFunctions) 8 p
  have hall : Run rt σ σ' W m m2 := (hc.run.mono fun p hp ↦ .inl hp).trans (hr.mono fun p hp ↦ hp.imp (fun hp ↦ by
    rw [scratch_iff (by rw [hrsp1, hf]; omega), hrsp1, hf] at hp
    unfold Low
    omega) id)
  have hst : ∀ p, (InRange (la hrkDevice) 8 p ∨ InRange (la hrkOsFunctions) 8 p) → Stat p := fun p hp ↦
    hp.elim (fun hp ↦ ⟨_, Init.dev_mem, hp⟩) fun hp ↦ ⟨(la hrkOsFunctions, 8), by simp [hrkWrites], hp⟩
  have hW : ∀ p, W p → Wr S m0 p := fun p hp ↦ hp.elim (low_wr he) fun hp ↦ .inr (hst p hp)
  have hB : Body rt S σ0 m0 σ' m2 := ⟨hM.run.trans (hall.mono hW), hrsp.trans (by rw [hrsp1]),
    (hsv .rbp rfl).trans hc.rbp, hdf⟩
  refine ⟨σ', hB, ⟨hsv .rbx rfl, hsv .r12 rfl, hsv .r14 rfl⟩, fun h0 ↦ ⟨hB, fun q hq ↦ ?_, ?_⟩,
    fun h0 hpm ↦ (hdv.resolve_left fun h ↦ h0 h.1).2 (he.toBase.mask
      (hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)) (fun _ hp ↦ he.wr hp) hpm)⟩
  · have hq1 : 64 ≤ q.1 ∧ q.1 ≤ 112 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : ∀ i < 8, (fr m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 112 + q.1 + i :=
      fun i hi ↦ by rw [addr_add, toNat_add_of_lt (by omega)]; omega
    have hsr : ∀ i < 8, scratchRet m0 S (fr m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [scratchRet_iff h1 h2, ha i hi]
      omega
    refine hall.word (hM.saved q hq) (fun i hi ↦ ?_) fun i hi hl ↦ ?_
    · exact hM.run.not_own (stackOk_mapped he.rt.1 (hsr i hi)) (he.rt.2.2.2.1 _ (hsr i hi))
    · rcases hl with hl | hl
      · unfold Low at hl
        rw [ha i hi] at hl
        omega
      · exact (he.stat_ok (hst _ hl)).2.2 (hsr i hi)
  · have hpw : ∀ r ∈ [(la hrkAvail, 1), (la hrkInsecure, 1)], r ∈ hrkWrites ∧ r.2 = 1 ∧
        Apart r.1 r.2 (la hrkDevice) 8 ∧ Apart r.1 r.2 (la hrkOsFunctions) 8 := by
      have h := he.wap
      simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false] at h
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by simp [hrkWrites, getrandomStatics, hrkAvail], rfl, (h.1 _ (.inl rfl)).symm,
          h.2.1 _ (.inr rfl)⟩
      · exact ⟨by simp [hrkWrites, getrandomStatics, hrkInsecure], rfl, (h.1 _ (.inr (.inl rfl))).symm,
          h.2.2.1 _ rfl⟩
    have key : ∀ r ∈ [(la hrkAvail, 1), (la hrkInsecure, 1)], ∀ v, WordAt m.dmem r.1 1 v → WordAt m2.dmem r.1 1 v :=
      fun r hr v hv ↦ by
        obtain ⟨hw, h12, had, hao⟩ := hpw r hr
        have hn := (he.st r hw).2.1
        refine stat_word he hM.run hall hw (by omega) (fun i hi hx ↦ ?_) hv
        have hin := inRange_at hn (i := i) (by omega)
        rcases hx with hx | hx | hx
        · exact (he.stat_ok ⟨r, hw, hin⟩).2.2 (he.scr (low_scratch h1 hx))
        · exact not_inRange_of_apart hn (he.st _ Init.dev_mem).2.1 had hin hx
        · exact not_inRange_of_apart hn (he.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 hao hin hx
    obtain ⟨⟨a, ha, h4⟩, ⟨b, hb, h5⟩, -⟩ := hM.stat
    exact ⟨⟨a, ha, key (la hrkAvail, 1) (by simp) a h4⟩, ⟨b, hb, key (la hrkInsecure, 1) (by simp) b h5⟩, .inr (hdv.resolve_right fun h ↦ h.1 h0).2⟩

/-- **`/dev/urandom`**: the file opened if it is not, then read. -/
theorem urandom (he : Entry rt S σ0 m0) (hS : 832 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W F : Seen} {A : Label → Int64 → Prop} (hA : Sites A k ko)
    (hW : HrkCallsWith rt Cm U S0 e W) (hO : OnceCallContSpec rt (544 + S0)) {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D) (σ : RtState) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 112))
    (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data)
    (hw : WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F e) {q : Nat} :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS1 : 112 ≤ S := by omega
  -- The read, from the loop's head.
  have rd : ∀ (q : Nat) (σ : RtState) (st : MachineState), st.pc = Host.addrOf (k + 137) → Mid rt S σ0 m0 σ st.data →
      Buf m0 st.data → Eventually (step1 Host.exe) (E q F) st := fun q σ st hpc hM hB ↦ by
    obtain ⟨n, hn, hst⟩ := hX.start hM.run.inv q
    exact Eventually.mono (read_loop he (by omega) hp hpi hX hA.read hW hw _ n σ st (Nat.le_refl _) hn hpc hM hB) (hst F)
  rcases hM.stat.2.2 with h3 | h0
  · refine mwalk he hS1 hp hM.toBody none (fun _ h ↦ nomatch h) w112b 117 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial (known_word rfl (by decide) h3) fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    have hc := called_of he hS1 hM.toBody h.1 hk hs rfl rfl
    have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
    have hb : Base rt (S - 112) σ st1.data := he.toBase.step
      (hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)) (fun _ hp ↦ he.wr hp) (j := 112) hc.rsp (by omega)
      (by decide) hc.df
    have hd1 : WordAt st1.data.dmem (la hrkDevice) 4 3 :=
      stat_word he hM.run hc.run Init.dev_mem (by simp) (fun i hi hx ↦
        (he.stat_ok ⟨_, Init.dev_mem, inRange_at (he.st _ Init.dev_mem).2.1 (by simp only; omega)⟩).2.2
          (he.scr (low_scratch he.rt.1.1 hx))) h3
    refine Init.init_ok (by omega) hpn hpd hpo hpi hA.open64 hW hO hX.toKeeps (h.2.2.1.trans (hpn.label (j := 0) rfl)) hb hd1 (by rw [show rspOf st1.data = _ from hc.rsp]; exact .inr rfl)
      fun q F' hle st2 ⟨hpc2, hrsp2, hpost⟩ ↦ ?_
    obtain ⟨σ', hB2, hr2, hM2, hF2⟩ := init_back he hS hM hc hpost hrsp2
    have hBf2 := (hr1.trans hr2).buf hB
    refine goal_cut hX (n := q) (fun _ _ h ↦ h) (C := fun st' ↦ st'.pc = Host.addrOf (k + 137) ∧ ∃ σ', Mid rt S σ0 m0 σ' st'.data ∧ Buf m0 st'.data) ?_ fun st' ⟨h1, σ', h2, h3⟩ ↦ (rd q σ' st' h1 h2 h3).mono (hX.up hle)
    refine mwalk he hS1 hp hB2 none (fun _ h ↦ nomatch h) w117 0 [(0, 0, 64)] rfl rfl (hpc2.trans h.2.2.2)
      (body_ok hB2) trivial (fun _ h ↦ nomatch h) fun lf hlf st3 h3 hk3 hs3 ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · have hax : reg st2.data .rax = 0#64 := and64.symm.trans (of_decide_eq_true (eq64.symm.trans h3.2.1.1))
      exact .done _ (.inr (.inr ⟨h3.2.2, σ', (leaf_mid he hS1 (hM2 hax) h3.1 hk3 hs3 rfl rfl).1,
        hBf2.congr (h3.1.regs .rbx _ rfl) (h3.1.regs .r14 _ rfl)⟩))
    · exact fail_end he hS1 hp (leaf_body he hS1 hB2 h3.1 hk3 hs3 rfl rfl)
        (fun hpm ↦ ⟨hw.imp_right (.mono hle), .inl (hF2 (fun h0 ↦ of_decide_eq_false (eq64.symm.trans h3.2.1.1) (and64.trans h0)) hpm)⟩) h3.2.2
  · refine mwalk he hS1 hp hM.toBody none (fun _ h ↦ nomatch h) w112a 0 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
      trivial (known_word rfl (by decide) h0) fun lf hlf st1 h hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    exact rd q σ st1 h.2.2 (leaf_mid he hS1 hM h.1 hk hs rfl rfl).1
      (hB.congr (h.1.regs .rbx _ rfl) (h.1.regs .r14 _ rfl))

/-- **The body's state after the prologue**, at a leaf that saved the caller's registers. -/
theorem entry_mid (he : Entry rt S σ0 m0) (hS : 112 ≤ S) {m1 : MachineData} {ret : BitVec 64} {S1 : SState}
    (hm : Match (envAt m0 m0 ret none) S1 m1) (hk : Kept m0.dmem m1.dmem)
    (hs : SameOutside m0.dmem m1.dmem (InLim (envAt m0 m0 ret none) [(0, 0, 112)]))
    (h1 : S1.reg .rsp = some (.ptr 0 8)) (h2 : S1.reg .rbp = some (.ptr 0 104))
    (h3 : S1.reg .rbx = some (.lit 16)) (h4 : S1.reg .r14 = some (.ptr 0 40))
    (hw : ∀ q ∈ pops, ∀ i < 8, findWrite 0 (q.2 + i) S1.mem = some (.reg q.1, i)) :
    Mid rt S σ0 m0 σ0 m1 ∧ Buf m0 m1 := by
  have h1' := he.rt.1.1
  have h2' := he.rt.1.2.1
  have hf := fr_toNat he.rt hS
  have hs' : SameOutside m0.dmem m1.dmem (scratch m0 S) := fun p hp ↦ hs p fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hp (by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    rw [scratch_iff h1']
    simp only at h5 h6
    omega)
  have hr : Run rt σ0 σ0 (scratch m0 S) m0 m1 := he.toBase.run_of hk hs' (fun p hp ↦ .inl (he.scr hp)) (he.toBase.os_same hs' fun p hp ↦ he.toBase.os_scr (he.scr hp))
  have hst : ∀ {r : BitVec 64 × Nat} {n v : Nat}, r ∈ hrkWrites → n ≤ r.2 → WordAt m0.dmem r.1 n v →
      WordAt m1.dmem r.1 n v := fun {r n v} hr0 hn hv ↦
    stat_word he (Run.refl he.rt) hr hr0 hn (fun i hi hx ↦
      (he.stat_ok ⟨r, hr0, inRange_at (he.st r hr0).2.1 (by omega)⟩).2.2 (he.scr hx)) hv
  refine ⟨⟨⟨hr.mono fun p hp ↦ .inl hp, hm.regs .rsp _ h1, hm.regs .rbp _ h2, hm.df.trans he.df⟩, fun q hq ↦ ?_, ?_⟩,
    ?_⟩
  · have hw8 : ∀ q ∈ pops, q.2 + 8 ≤ 120 := by simp [pops]
    have sv : ∀ q ∈ pops, WordAt m1.dmem (fr m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat := fun q hq ↦
      word_written hm (r := 0) (o := q.2) (n := 8) (b := fr m0) (sz := 120) (v := .reg q.1) rfl (hw8 q hq) (hw q hq)
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv (.rbx, 64) (by simp [pops])
    · exact sv (.r12, 72) (by simp [pops])
    · exact sv (.r13, 80) (by simp [pops])
    · exact sv (.r14, 88) (by simp [pops])
    · exact sv (.r15, 96) (by simp [pops])
    · exact sv (.rbp, 104) (by simp [pops])
    · have ht : fr m0 + BitVec.ofNat 64 112 = rspOf m0 := BitVec.sub_add_cancel _ _
      simp only
      rw [ht]
      have hb : ∀ i < 8, (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := fun i hi ↦
        toNat_add_of_lt (by omega)
      refine (wordAt_ret fun i hi ↦ stackOk_mapped he.rt.1 ?_).of_off hs' fun i hi hx ↦ ?_
      · rw [scratchRet_iff h1' h2', hb i hi]
        omega
      · rw [scratch_iff h1', hb i hi] at hx
        omega
  · obtain ⟨⟨a, ha, h5⟩, ⟨b, hb, h6⟩, h7⟩ := he.stat
    exact ⟨⟨a, ha, hst (r := (la hrkAvail, 1)) (by simp [hrkWrites, getrandomStatics, hrkAvail]) (by simp) h5⟩,
      ⟨b, hb, hst (r := (la hrkInsecure, 1)) (by simp [hrkWrites, getrandomStatics, hrkInsecure]) (by simp) h6⟩,
      h7.imp (hst Init.dev_mem (by simp)) (hst Init.dev_mem (by simp))⟩
  · have hbx : (reg m1 .rbx).toNat = 16 := by rw [show reg m1 .rbx = 16#64 from hm.regs .rbx _ h3]; rfl
    have h14 : (reg m1 .r14).toNat = (rspOf m0).toNat - 112 + 40 := by
      rw [show reg m1 .r14 = fr m0 + BitVec.ofNat 64 40 from hm.regs .r14 _ h4, toNat_add_of_lt (by omega), hf]
    unfold Buf
    omega

/-- **`hashmap_random_keys`**, from its entry. -/
theorem main_ok (hS : 832 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W F : Seen} {A : Label → Int64 → Prop} (hA : Sites A k ko)
    (hW : HrkCallsWith rt Cm U S0 e W) (hO : OnceCallContSpec rt (544 + S0)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 0))
    (he : Entry rt S σ0 st.data) {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 st.data k E D) {q : Nat} : Eventually (step1 Host.exe) (E q F) st := by
  have hS1 : 112 ≤ S := by omega
  have h1 := he.rt.1.1
  have hf := fr_toNat he.rt hS1
  have hr0 : Run rt σ0 σ0 (Wr S st.data) st.data st.data := Run.refl he.rt
  have hrest := fun (q : Nat) F' (_ : Seen.Le F F') ↦ urandom (q := q) (F := F') he hS hp hpn hpd hpo hpi hA hW hO hX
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
  refine walk_run hp wEntry hwf (rets_ok (j := 0) rfl rfl) hpc
    (run_match he hr0 (regs := [(.rsp, .ptr 0 112)]) (bd := [(.bin .and .W64 (.ptr 0 40) (.lit 15), 1)]) (kn := [])
      ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ ⟨hal, trivial⟩ fun _ h ↦ nomatch h) [(0, 0, 112)]
    (fun lf hlf ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · obtain ⟨hM, hB⟩ := entry_mid he hS1 h.1 hk hs rfl rfl rfl rfl (by decide +kernel)
    refine hrest q F .refl σ0 st1 h.2.2 hM hB (.inl ?_)
    -- `GETRANDOM_AVAILABLE` is `0`.
    obtain ⟨a, ha, hav⟩ := he.stat.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · exact hav
    have hl : (envAt st.data st.data (Host.addrOf (k + 0)).toBitVec none).load 1 0 1 = BitVec.ofNat 64 1 :=
      load_word (BitVec.add_zero _) hav
    have h0 := of_decide_eq_true (zero8.symm.trans h.2.1.1)
    simp only [Sym.eval, UnOp.apply, hl] at h0
    exact absurd h0 (by decide)
  · obtain ⟨hM, hB⟩ := entry_mid he hS1 h.1 hk hs rfl rfl rfl rfl (by decide +kernel)
    obtain ⟨n, hn, hst⟩ := hX.start hM.run.inv q
    obtain ⟨b, hb, hw⟩ := hM.stat.2.1
    -- The slot's word.
    have hcx : reg st1.data .rcx = (Sym.load 5 0 8).eval (envAt st.data st.data (Host.addrOf (k + 0)).toBitVec none) :=
      h.1.regs .rcx _ rfl
    have hg : Weak st.data (reg st1.data .rcx) := fun h0 ↦ Or.elim he.weak
      (fun hs ↦ ⟨h0, hs, hcx.trans (load_reg (a := gotAddr "getrandom") (BitVec.add_zero _) hs)⟩)
      fun hs ↦ absurd (hcx.trans (load_eval (a := gotAddr "getrandom") (BitVec.add_zero _) hs)) h0
    exact (rand_loop he (by omega) hp hX hA.getrandom hA.syscall hW hrest _ n σ0 st1 b rfl hn (.inl ⟨h.2.2, hg⟩) hM hB ⟨hb, hw⟩).mono (hst F)

end

end Main

public section

variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}

/-- **`hashmap_random_keys_spec` in a set `On` of states, with each cause before its stop**: the calls that the cause names have their entry and their return in `On`, returned to the function's own code, and the run goes from their returns to the stop (`Seen.before`). -/
theorem hashmap_random_keys_before (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) : ∀ σ m, LeafPre rt S σ m → Eventually (step1 Host.exe)
      (fun st ↦ Main.Goal (fun st ↦ ¬ On st) (V.before On (LeafSite k ko) st) e rt S σ m k st) ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := fun _ _ hm ↦
  (Main.main_ok (st := ⟨_, _⟩) (F := .none) hS hp hpn hpd hpo hpi leafSites hL.lowers (OnceWalk.onceCallCont_spec hpc)
    (hp.label (j := 0) rfl) ⟨Base.of_pre hm, hm.2.2.1.1⟩ (Main.ends_on (On := On)) (q := 0)).mono fun _ h ↦ h.goal.imp_right (Or.imp_left (.mono (Seen.Le.refl.sup none_le)))

/-- **`hashmap_random_keys_spec` inside the run from `s0`**: each stop's cause is a call that a run from `s0` can make (`Seen.inRun`), or no run from `s0` reaches the end. -/
theorem hashmap_random_keys_in {s0 : MachineState} (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) : ∀ σ m, LeafPre rt S σ m → Eventually (step1 Host.exe) (Main.Goal (fun st ↦ ¬ Runs Host.exe s0 st) (V.inRun s0) e rt S σ m k)
      ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  fun σ m hm ↦ (hashmap_random_keys_before (On := Runs Host.exe s0) hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.imp_left (.mono before_inRun)

/-- **`hashmap_random_keys` from its pinned code.** From its entry state it returns as `LeafPost` says, or is at one
of its two real stops with the stop's cause (`Stopped`): the call of `panic_fmt`, for a failure of `getrandom` without
a fallback, or the call of `unwrap_failed`, for a fallback device that does not supply the bytes. -/
theorem hashmap_random_keys_spec (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) : ∀ σ m, LeafPre rt S σ m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LeafPost rt S σ m st.data) ∨ Stopped V e m k st)
      ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  fun σ m hm ↦ Eventually.mono (eventually_tied (hashmap_random_keys_in hS hp hpn hpd hpo hpi hpc hL σ m hm)) fun _ h ↦
    h.imp_right fun h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, refused_inRun h.2.2⟩) fun h ↦ ⟨h.1, h.2.1, fun hm ↦ noDevice_inRun (h.2.2 hm)⟩

/-- **The regular return.** Where no call of `getrandom` fails without a fallback, and the fallback's calls do not fail
or `GETRANDOM_AVAILABLE` is set and no failure has a fallback, the function returns. -/
theorem hashmap_random_keys_returns (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) (hr : ¬ Refused V e) (σ : RtState) (m : MachineData) (hm : LeafPre rt S σ m)
    (hpm : PathMaskAt m.dmem) (hd : ¬ NoDevice V e m) : Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LeafPost rt S σ m st.data)
      ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m hm).mono fun _ h ↦
    h.resolve_right fun h ↦ h.elim (fun h ↦ hr h.2.2) fun h ↦ hd (h.2.2 hpm)

#guard_axioms hashmap_random_keys_before
#guard_axioms hashmap_random_keys_in
#guard_axioms hashmap_random_keys_spec
#guard_axioms hashmap_random_keys_returns

end

end ProverAsm.Runtime.Hrk
