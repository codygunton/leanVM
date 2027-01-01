module

public import ProverAsm.Runtime.X64.Topology.Mount.Line
public import ProverAsm.Runtime.X64.Topology.IoEnv
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: a line is read

`at150`: to the call of `read` for the next chunk (`AtRead`), where the walks end. `at143`: the loop over what is left of a chunk, which ends as every round takes a byte of it. It leaves with
a line (`Done`) or at the next `read`. `read_failed`: a failed `read` is made again after `EINTR`, else it leaves with an error (`Fail`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- **The state at `310` after an error** `v`: R13's low byte is set, `T` has been read. -/
structure Fail [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (w : W) (T : List UInt8) (v : BitVec 64) (m : MachineData) : Prop where
  ok : w.Ok
  an : An rt S σ0 R m0 8 σ w [] [(.r12, BitVec.ofNat 64 T.length), (.r14, v)] 0 T m
  r13 : (reg m .r13).setWidth 8 ≠ 0#8
  err : IoErrOk v
  len : T.length ≤ w.cap

/-- The way on after an error. -/
abbrev FailTo [Host] (Q : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) :
    Prop :=
  ∀ st' σ' w' T' v, st'.pc = Host.addrOf (k + 310) → Fail rt S σ0 R m0 σ' w' T' v st'.data →
    Eventually (step1 Host.exe) Q st'

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb e : BitVec 64} {R L : List Blk}
  {m0 m m1 : MachineData}

/-- **`read` into a block** of the caller's. -/
theorem eff_read {p : BitVec 64} {n : Nat} (h1 : RtPost rt S' σ σ' (InRange p n) m m1) (h2 : NoGift σ σ' m)
    (h3 : σ'.live = σ.live) (h4 : HoleKept m m1) (h5 : m1.df = false) :
    Eff rt S' σ σ' NoG [(p, n)] [(p, n)] m m1 :=
  ⟨rtPost_mono h1 (fun _ h ↦ .inr (inBlks_single.mpr h)) fun _ h ↦ h.elim, fun q hq ↦ (h2 q hq).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun b hb _ hp ↦ .inr (.inr ⟨b, hb, hp⟩), h4, h5, fun _ hb ↦ .inl (h3 ▸ hb)⟩

/-- `errno`, as a walk's range. -/
theorem Ent.errno_win (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) (ho : ErrnoOwned σ m.dmem e) :
    Win S m0 m (e, 4) :=
  ⟨Nat.succ_pos 3, ho.1, ho.2.1, fun i hi hq ↦ zone_off_stack he.pre no_blk hq (hB.own _ (ho.2.2 i hi))⟩

theorem osTab_mem : ((Kraken.label! hrkOsTable).toBitVec, 24) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

end

section
variable [Host] {rt : Runtime} {Q : MachineState → Prop} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8} {i : Nat}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

/-- **`__errno_location`.** -/
theorem An.errno (h : An rt S σ0 R m0 0 σ w ex rg i T st.data) (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hT : i + T.length ≤ w.cap) (hpc : st.pc = Kraken.label! "__errno_location" ∧ retOf st.data = Host.addrOf (k + j))
    (hks : keptOk (ex ++ core m0 w) = true) (hg : (rg.all fun q ↦ calleeSaved q.1) = true)
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → An rt S σ0 R m0 8 σ w ex rg i T st'.data → reg st'.data .rax = e →
      ErrnoOwned σ st'.data.dmem e → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hp := h.fm.callPre c.he c.hS
  refine Eventually.bind (Spec.apply (c.hD.errno σ) hpc.1 hp) fun st2 ⟨p1, p2, r1, r2, r3, r4⟩ ↦ ?_
  have b := h.fm.ret0 c.he c.hS hpc.2 p1 p2 (eff_scratch hp r1 r4) (List.Perm.refl _) hks
  obtain ⟨h1, h2⟩ := h.back hw hT b (fun _ _ _ _ h ↦ h) hg
  exact cont st2 h1 h2 r2 r3

/-- **From `158`**: the error of the call in `errno`; is it `EINTR`? Both answers are allowed. -/
theorem at158 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap)
    (h : An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (hax : reg st.data .rax = e) (ho : ErrnoOwned σ st.data.dmem e) (hpc : st.pc = Host.addrOf (k + 158))
    (cont : ∀ st', st'.pc = Host.addrOf (k + 169) →
      An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  have hwE := c.he.errno_win h.fm.body ho
  have hwO : ∀ {m : MachineData}, KeptOff (Zone σ0 [] m0) m0.dmem m.dmem → Win S m0 m ((Kraken.label! hrkOsFunctions).toBitVec, 8) :=
    fun hk ↦ caller_nil hk c.he.osf (Nat.succ_pos 7)
  have htm : Mapped m0.dmem (Kraken.label! hrkOsTable).toBitVec 24 := hrkReads_mapped c.he.keys osTab_mem
  have hwT : ∀ {m : MachineData}, KeptOff (Zone σ0 [] m0) m0.dmem m.dmem → Win S m0 m ((Kraken.label! hrkOsTable).toBitVec, 24) :=
    fun hk ↦ c.he.hrk_win hk osTab_mem htm (Nat.succ_pos 23)
  have hOT := c.he.random.2.2.2.2.2.1 _ osf_mem _ osTab_mem
  have hOE : Apart (Kraken.label! hrkOsFunctions).toBitVec 8 e 4 := by
    refine apart_of_off (Nat.succ_pos 7) (Nat.succ_pos 3) c.he.osf.2.1 hwE.2.2.1 fun y hy hq ↦ ?_
    obtain ⟨z, hz, hq⟩ := inRange_off hq
    exact (c.he.wr.1 _ (.inr (.inr (Hrk.inRange_at c.he.osf.2.1 hy)))).2 (h.fm.body.own _ (hq ▸ ho.2.2 z hz))
  -- From `163`, `OS_FUNCTIONS` holding std's table.
  have go : ∀ st1, st1.pc = Host.addrOf (k + 163) →
      An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st1.data →
      WordAt st1.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 (Kraken.label! hrkOsTable).toBitVec.toNat →
      Eventually (step1 Host.exe) Q st1 := fun st1 p1 h1 w1 ↦ by
    have w2 := c.he.hrk_word h1.fm.body osTab_mem htm (o := 16) (n := 8) (show 16 + 8 ≤ 24 by decide)
      (v := (Kraken.label! hrkIsInterrupted).toBitVec.toNat) c.he.random.2.2.1
    refine Fm.stepR (j := 169) c.hp w163 c.he c.hS' h1.fm [((Kraken.label! hrkOsFunctions).toBitVec, 8),
      ((Kraken.label! hrkOsTable).toBitVec, 24)] p1 rfl rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hwO h1.fm.body.kept
        · exact hwT h1.fm.body.kept)
      ⟨(h1.rv (r := .r13) (by simp)).trans (eval_ptr (sz := fsz + 8) rfl 448).symm, trivial⟩ ⟨rfl, rfl, trivial⟩
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact slot_kn w1
        · refine WordAt.bytes ?_
          exact w2) trivial [(0, 0, 8), (0, 448, 464)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st2 l ↦ ?_, trivial⟩
    have h2 := (h1.leaf hw hT0 l (d := 0) (rg' := [(.r15, w.B), (.r12, BitVec.ofNat 64 T.length),
      (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 448))
    have hst : StackOk st2.data S0 := (h2.fm.callPre c.he c.hS).1.1
    refine Eventually.bind (Spec.apply c.hD.intr l.pc.1 (StackOk.down hst (Nat.zero_le _))) fun st3 ⟨g1, g2, g3, g4,
        g5, _⟩ ↦ ?_
    refine cont st3 (g1.trans l.pc.2) ⟨⟨h2.fm.body.congr g3, ⟨by rw [g2, h2.fm.fr.rsp0], fun q hq ↦ by
      rw [g3]; exact h2.fm.fr.saved q hq, fun _ h ↦ (nomatch h), g5.trans h2.fm.fr.df⟩,
      (g4 .rbp rfl (by decide)).trans h2.fm.rbp⟩, by rw [g3]; exact h2.chunk,
      by rw [g3]; exact h2.text, fun q hq ↦ ?_⟩
    refine Eq.trans (g4 q.1 ?_ ?_) (h2.regs q hq) <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;>
          first | rfl | (intro h; cases h))
  refine Fm.step (j := 0) c.hp w158 c.he c.hS' h.fm [((Kraken.label! hrkOsFunctions).toBitVec, 8)]
    [((Kraken.label! hrkOsTable).toBitVec, 24), (e, 4)] hpc rfl rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hwO h.fm.body.kept
      · exact hwT h.fm.body.kept
      · exact hwE) (List.pairwise_singleton _ _) (fun x hx r hr ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hOT
      · exact hOE) ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
    [(1, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl (fun x hx p hp ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      exact .inr (.inr hp)) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · refine go st1 l.pc (h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h) ?_
    have h1 := word_written l.hm (r := 1) (o := 0) (n := 8) (b := (Kraken.label! hrkOsFunctions).toBitVec) (sz := 8) rfl
      (by decide) (v := .label hrkOsTable) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  · refine go st1 l.pc (h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h) ?_
    have hm := c.he.osf.1
    have hm' : Mapped st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 := fun y hy ↦ h.fm.body.kept _ (not_zone c.he.osf (fun _ _ ↦ not_inBlks_nil) y hy) (hm y hy)
    have h1 := wordAt_self hm'
    have h2 := of_decide_eq_true (eq64.symm.trans (of_not_f l.hc.1))
    have h3 : BitVec.ofNat 64 (wordOf st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8) =
        (Kraken.label! hrkOsTable).toBitVec := (load_word (a := (Kraken.label! hrkOsFunctions).toBitVec)
      (BitVec.add_zero _) h1).symm.trans h2
    have h4 : wordOf st.data.dmem (Kraken.label! hrkOsFunctions).toBitVec 8 < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    rw [← h3, nlit h4]
    exact h1.of_agree fun y _ ↦ l.same [] rfl _ fun ⟨_, h, _⟩ ↦ nomatch h

/-- The bytes of a call that writes the read buffer only. -/
theorem An.fromB (h : An rt S σ0 R m0 0 σ w ex rg 0 T st.data) (hT : T.length ≤ w.cap) {σ' : RtState} {st2 :
    MachineState}
    (b : Bk rt S k σ0 R m0 (ex ++ core m0 w) j NoG [(w.p, w.cap)] st.data σ' w.L st2)
    (hg : (rg.all fun q ↦ calleeSaved q.1) = true) {P : Nat} {C : List UInt8}
    (hC : BytesAt st2.data.dmem (w.B + BitVec.ofNat 64 P) C) :
    An rt S σ0 R m0 8 σ' { w with P := P, C := C } ex rg 0 T st2.data :=
  ⟨b.fm, hC, bytes_keep (h.fm.blkRd An.memP).2 (by omega) h.text fun q hq ↦
    b.blk _ (List.mem_singleton_self _) q hq id, fun q hq ↦ (b.sv q.1 (List.all_eq_true.mp hg q hq)).trans (h.regs q
        hq)⟩

omit [Host] in
/-- The bytes at `a`, as a list. -/
theorem bytes_here {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : BytesAt d a (NativeRustcX64.bytesOf d a n) := fun j hj ↦ by
  have hj' : j < n := by simpa [NativeRustcX64.bytesOf] using hj
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h j hj')
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hv, Option.getD_some]

/-- **From `150`**: to the next `read`. -/
theorem at150 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap)
    (h : An rt S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (hpc : st.pc = Host.addrOf (k + 150)) : Eventually (step1 Host.exe) Q st := by
  refine Fm.stepS (j := 155) c.hp w150 c.he c.hS' h.fm (c.he.hrk_slot h.fm.body (by simp [hrkLibcSyms])) hpc rfl
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, trivial⟩
  exact .done _ (c.read _ ⟨l.pc.1, l.pc.2, σ, w, T, hw, hT, (l.hm.regs .rsi _ rfl).trans (h.rv (r := .r15) (by simp)), congrArg BitVec.toNat (l.hm.regs .rdx _ rfl),
    h.leaf hw (by omega) l (d := 0) rfl rfl rfl fun _ h ↦ h⟩)

/-- **After a failed `read`**, from its test: `read` again, or an error. -/
theorem read_failed (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap) (fail : FailTo Q rt S k σ0 R m0)
    (h : An rt S σ0 R m0 0 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (hpc : st.pc = Kraken.label! "__errno_location" ∧ retOf st.data = Host.addrOf (k + 158)) : Eventually (step1 Host.exe) Q st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  refine h.errno c hw hT0 (j := 158) hpc rfl rfl fun st4 p4 h4 e4 o4 ↦ ?_
  refine at158 c hw hT h4 e4 o4 p4 fun st5 p5 h5 ↦ ?_
  refine Fm.step0 (ex' := [(520, BitVec.ofNat 64 T.length)] ++ core m0 w) (j := 0) c.hp w169 c.he c.hS' h5.fm p5 rfl
    [] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st6 l6 ↦ ?_, fun st6 l6 ↦ ?_, trivial⟩
  · exact at150 c hw hT (h5.leaf hw hT0 l6 (d := 8) rfl rfl rfl fun _ h ↦ h) l6.pc
  · obtain ⟨v, hv⟩ : ∃ v, v = reg st6.data .r14 := ⟨_, rfl⟩
    refine fail st6 σ w T v l6.pc ⟨hw, ((h5.leaf hw hT0 l6 (d := 8) (rg' := [(.r12, BitVec.ofNat 64 T.length)]) rfl
      rfl rfl (by simp)).addReg (r := .r14) hv.symm).sub (fun _ h ↦ nomatch h) (by simp), ?_, ?_, hT⟩
    · rw [show reg st6.data .r13 = _ from l6.hm.regs .r13 _ rfl]
      show BitVec.setWidth 8 (BitVec.replaceLow _ ((BitVec.ofNat 64 1).setWidth 8)) ≠ _
      rw [setWidth_replaceLow]
      decide
    · unfold IoErrOk
      rw [hv, show reg st6.data .r14 = _ from l6.hm.regs .r14 _ rfl, tag_code]
      decide

/-- **The return of `read`**, at `155`: `-1`, or `m` bytes, which are searched. -/
theorem at155 (c : Cx rt Q S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : T.length ≤ w.cap) (fail : FailTo Q rt S k σ0 R m0)
    (nx : ∀ N n, Next Q rt S k σ0 R m0 N n) {σ' : RtState} {st2 : MachineState}
    (h1 : An rt S σ0 R m0 0 σ w [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st.data)
    (b : Bk rt S k σ0 R m0 ([(520, BitVec.ofNat 64 T.length)] ++ core m0 w) 155 NoG [(w.p, w.cap)] st.data σ' w.L st2) (hc : CountOk 8192 st2.data) :
    Eventually (step1 Host.exe) Q st2 := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = (reg st2.data .rax).toNat := ⟨_, rfl⟩
  have eax : reg st2.data .rax = BitVec.ofNat 64 m := by rw [hm, ofNat_self]
  -- The bytes that are in the buffer now, `n` of them.
  have mk : ∀ n ≤ 8192, An rt S σ0 R m0 8 σ' { w with P := 0, C := NativeRustcX64.bytesOf st2.data.dmem w.B n } [(520, BitVec.ofNat 64 T.length)] (rgR m0 w T.length) 0 T st2.data := fun n hn ↦
    h1.fromB hT b rfl (P := 0) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact bytes_here fun i hi ↦ (b.fm.blkRd An.memB).1 i (show i < 8192 by omega))
  have len : ∀ n, (NativeRustcX64.bytesOf st2.data.dmem w.B n).length = n := fun n ↦ by simp [NativeRustcX64.bytesOf]
  have ok : ∀ n ≤ 8192, ({ w with P := 0, C := NativeRustcX64.bytesOf st2.data.dmem w.B n } : W).Ok := fun n hn ↦ ⟨hw.cap, by
    show 0 + (NativeRustcX64.bytesOf st2.data.dmem w.B n).length ≤ 8192
    rw [len]; omega⟩
  refine Fm.stepS (j := 158) c.hp w155 c.he c.hS' (mk 0 (by omega)).fm (c.he.hrk_slot b.fm.body (by simp [hrkLibcSyms])) b.pc rfl
    [(0, 0, 8), (0, 448, 464)] (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st3 l3 ↦ ?_, fun st3 l3 ↦ ?_, trivial⟩
  · -- `m` bytes.
    have hle : m ≤ 8192 := by
      refine hm ▸ hc.resolve_left fun h ↦ ?_
      exact absurd (h.trans (show -1#64 = BitVec.ofNat 64 18446744073709551615 by decide +kernel)) (of_ne (of_not_t l3.hc.1))
    have hrb : BitVec.ofNat 64 (0 + (NativeRustcX64.bytesOf st2.data.dmem w.B m).length) = BitVec.ofNat 64 m := by rw [Nat.zero_add, len]
    exact at182 c (ok m hle) hT ((((((mk m hle).leaf (ok m hle) hT0 l3 (d := 8)
      (rg' := [(.r12, BitVec.ofNat 64 T.length), (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg
      (r := .rbx) ((l3.hm.regs .rbx _ rfl).trans (eax.trans hrb.symm))).addReg (r := .r15)
      ((l3.hm.regs .r15 _ rfl).trans (eax.trans (congrArg _ (len m).symm))))).sub (fun _ h ↦ List.mem_append_left _ h)
      (by simp)) (l3.hm.regs .rcx _ rfl) l3.pc (nx _ _)
  · exact read_failed c (ok 0 (by omega)) hT fail ((mk 0 (by omega)).leaf (ok 0 (by omega)) hT0 l3 (d := 0) rfl rfl rfl fun _ h ↦ h) l3.pc

/-- **From `143`**: the line is read to its end, or to the next `read`; `N` bytes are in the line and the chunk. -/
theorem at143 (c : Cx rt Q S S0 k σ0 tb e R m0) {N : Nat}
    (done : ∀ st' σ' w' T', st'.pc = Host.addrOf (k + 310) → Done rt S σ0 R m0 σ' w' T' st'.data →
      T'.length + w'.C.length = N → Eventually (step1 Host.exe) Q st')
    (h : Ln rt S σ0 R m0 σ w T st.data) (hN : T.length + w.C.length = N)
    (hpc : st.pc = Host.addrOf (k + 143)) : Eventually (step1 Host.exe) Q st := by
  induction hn : w.C.length using Nat.strongRecOn generalizing σ w T st with
  | _ n ih =>
  have hT0 : 0 + T.length ≤ w.cap := by have := h.len; omega
  have hch := h.ok.chunk
  have ebx : reg st.data .rbx = BitVec.ofNat 64 (w.P + w.C.length) := h.an.rv (r := .rbx) (by simp)
  have nx : Next Q rt S k σ0 R m0 (T.length + w.C.length) w.C.length :=
    ⟨fun st' σ' w' T' p' h' hl hs ↦ ih _ (by omega) h' (by omega) p' rfl,
      fun st' σ' w' T' p' h' hs ↦ done st' σ' w' T' p' h' (by omega)⟩
  refine Fm.stepS (j := 0) c.hp w143 c.he c.hS' h.an.fm (c.he.hrk_slot h.an.fm.body (by simp [hrkLibcSyms])) hpc rfl []
    (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact at182 c h.ok h.len ((h.an.leaf h.ok hT0 l (d := 8) rfl rfl rfl
      fun _ h ↦ h).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (Eq.trans (subv ebx h.rcx (by omega))
        (congrArg _ (Nat.add_sub_cancel_left _ _))))) ((l.hm.regs .rcx _ rfl).trans h.rcx) l.pc nx
  · exact at150 c h.ok h.len (((h.an.leaf h.ok hT0 l (d := 8)
      (rg' := [(.r12, BitVec.ofNat 64 T.length), (.r14, BitVec.ofNat 64 T.length)]) rfl rfl rfl (by simp)).addReg
      (r := .r15) ((l.hm.regs .r15 _ rfl).trans (h.an.load (by simp)))).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 448))) l.pc

end

end

end ProverAsm.Runtime.Topo.Mount
