module

public import ProverAsm.Runtime.X64.Topology.Mount.Fill
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: a chunk is searched for a line feed

`at265`: `n` bytes of the chunk are taken; `do_reserve_and_handle` makes room if there is none. `at182`: the search
before that, or the end of the file.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

public section

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k j : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {T : List UInt8} {st : MachineState}

/-- **From `265`**: `n` bytes are taken. -/
theorem at265 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) {n : Nat} {v : BitVec 64} (ht : Took w n v)
    (hn0 : 0 < n) (hno : 10 ∉ T) (hi : MountInfoOk (T ++ (w.C ++ w.bs))) (hT : T.length ≤ w.cap)
    (h : An M S σ0 R m0 8 σ w [(600, v), (576, BitVec.ofNat 64 w.P), (520, BitVec.ofNat 64 T.length)]
      ((.r13, w.B + BitVec.ofNat 64 w.P) :: (.r15, BitVec.ofNat 64 n) :: rgL w T.length) 0 T st.data)
    (hpc : st.pc = Host.addrOf (k + 265))
    (nx : Next M S k σ0 R m0 (T.length + (w.C.length + w.bs.length)) (w.C.length + w.bs.length)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  have hn := (ht.next hno hi).1
  have hch := hw.chunk
  have hcap := h.cap_lt
  have e12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have e15 : reg st.data .r15 = BitVec.ofNat 64 n := h.rv (r := .r15) (by simp)
  have e1 : ∀ ret, (Sym.bin .sub .W64 (.load 0 504 8) (.reg .r12)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (w.cap - T.length) := fun ret ↦ subv (h.load (by simp)) e12 hT
  refine Fm.step0 (j := 299) c.hp w265 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  rotate_left
  · have h1 := le_of_above l.hc.1 e15 (e1 _) (by omega) (by omega)
    exact at270 c hw ht hn0 hno hi (by omega) ((h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h).sub (by simp)
      fun _ h ↦ h) l.pc nx
  have hlt : w.cap - T.length < n := by
    exact gt_of_above l.hc.1 e15 (e1 _) (by omega) (by omega)
  have h1 := h.leaf hw hT0 l (d := 0) rfl rfl rfl fun _ h ↦ h
  have hbuf : bufBlk w.p w.cap = [(w.p, w.cap)] := by
    have := hw.cap
    rw [bufBlk, ite_eq_right (by omega)]
  have hsw : w.L.Perm ([(w.p, w.cap)] ++ [(w.B, 8192)]) := List.Perm.swap _ _ _
  have a1 : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 504 := (l.hm.regs .rdi _ rfl).trans
    (eval_ptr (sz := fsz + 8) rfl 504)
  have a2 : (reg st1.data .rsi).toNat = T.length := 
    (congrArg BitVec.toNat (Eq.trans (l.hm.regs .rsi _ rfl) e12)).trans (nlit (by omega))
  have a3 : (reg st1.data .rdx).toNat = n := 
    (congrArg BitVec.toNat (Eq.trans (l.hm.regs .rdx _ rfl) e15)).trans (nlit (by omega))
  have ho := h1.fm.outOk c.he c.hS (o := 504) (n := 16) (by decide) (by decide) (by decide)
  have w1 := h1.fm.fr.saved (504, BitVec.ofNat 64 w.cap) (by simp)
  have w2 := h1.fm.fr.saved (512, w.p) (by simp)
  simp only at w1 w2
  rw [nlit (by omega)] at w1
  refine Eventually.bind (stop_apply (c.hD.reserve w.fd w.bs σ w.cap w.p) l.pc.1 ⟨by
    rw [hbuf]; exact with_ok (h1.fm.callOk c.he c.hS hsw) h1.rest, by rw [a1]; exact ho.1, by
    rw [a1, hbuf]
    exact fun y hy ⟨b, hb, hq⟩ ↦ ho.2 y hy ⟨b, by
      rw [List.mem_singleton] at hb; subst hb; exact An.memP, hq⟩, by rw [a1]; exact w1, by
    rw [a1, addr_add]; exact w2, by rw [a2, a3]; omega,
    l.hm.regs .rcx _ rfl, l.hm.regs .r8 _ rfl, by rw [a2]; omega, by
      rw [a3]; exact fun h ↦ absurd h (by omega)⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨g1, g2, σ', cap', p', ef, w1', w2', hcap', hby⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  rw [a1] at ef w1' w2'
  rw [addr_add] at w2'
  rw [a2, a3] at hcap'
  rw [hbuf, show bufBlk p' cap' = [(p', cap')] by rw [bufBlk, ite_eq_right (by omega)]] at ef
  obtain ⟨ef, hrest⟩ := with_eff ef
  have b := h1.fm.retF c.he c.hS l.pc.2 g1 g2 (a := 504) (n := 16) ef hsw (ex' := [(600, v),
    (576, BitVec.ofNat 64 w.P), (520, BitVec.ofNat 64 T.length), (480, reg m0 .rdx), (488, reg m0 .rsi), (528, w.B),
    (584, w.f), (592, reg m0 .rdi)]) (by simp) rfl (by decide) (by decide) rfl
  have hmp : (p', cap') ∈ [(p', cap')] ++ [((w.B, 8192) : Blk)] := List.mem_cons_self
  have hmB : (w.B, 8192) ∈ [(p', cap')] ++ [((w.B, 8192) : Blk)] := List.mem_cons_of_mem _ List.mem_cons_self
  have hcl := (b.fm.blk_lt hmp).1
  have h2 := (b.fm.add w2').add (o := 504) (x := BitVec.ofNat 64 cap') (by rw [nlit (by omega)]; exact w1')
  have hw' : ({ w with p := p', cap := cap' } : W).Ok := ⟨by show 0 < cap'; omega, hw.fd, hw.chunk⟩
  refine Fm.step0 (j := 0) c.hp w299 c.he c.hS' h2 b.pc rfl [(0, 552, 560)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st3 l3 ↦ ?_, trivial⟩
  have w3 := l3.word 552 (.load 0 512 8) (x := p') (by decide) rfl (h2.fr.load (by simp))
  have hg : ∀ r x, calleeSaved r = true → reg st1.data r = x → reg st2.data r = x := fun r _ hr hx ↦
    (b.sv r hr).trans hx
  refine at270 (w := { w with p := p', cap := cap' }) c hw' ht hn0 hno hi hcap'
    ⟨(((l3.fm 8 rfl rfl).add w3).sub (by simp)).perm (List.Perm.swap _ _ _), l3.rest hrest,
      l3.bytes hmB (by omega) (bytes_keep (h1.fm.blkRd An.memB).2 (by omega) h1.chunk fun q hq ↦
        b.blk _ (List.mem_singleton_self _) q hq (h1.off_frame c.he c.hS' (by decide) An.memB hq)),
      l3.bytes hmp (show 0 + T.length ≤ cap' by omega) fun y hy ↦ ?_, fun q hq ↦ ?_⟩ l3.pc nx
  · have hyc : y < w.cap := by omega
    have h3 := h1.text y hy
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3 ⊢
    refine (hby y (by simpa [NativeRustcX64.bytesOf] using hyc)).trans ?_
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [h3, Option.getD_some]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (l3.hm.regs .r13 _ rfl).trans (hg _ _ rfl (h1.rv (r := .r13) (by simp)))
    · exact (l3.hm.regs .r15 _ rfl).trans (hg _ _ rfl (h1.rv (r := .r15) (by simp)))
    · exact (l3.hm.regs .r12 _ rfl).trans (h2.fr.load (by simp))
    · exact (l3.hm.regs .r14 _ rfl).trans (hg _ _ rfl (h1.rv (r := .r14) (by simp)))
    · exact (l3.hm.regs .rbx _ rfl).trans (hg _ _ rfl (h1.rv (r := .rbx) (by simp)))

/-- **From `182`**: the chunk `w.C` is searched, or the file has ended. -/
theorem at182 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hno : 10 ∉ T) (hi : MountInfoOk (T ++ (w.C ++ w.bs)))
    (hT : T.length ≤ w.cap) (hend : w.C = [] → w.bs = [])
    (h : An M S σ0 R m0 8 σ w [(520, BitVec.ofNat 64 T.length)] ((.r15, BitVec.ofNat 64 w.C.length) :: rgL w T.length) 0
      T st.data) (hcx : reg st.data .rcx = BitVec.ofNat 64 w.P) (hpc : st.pc = Host.addrOf (k + 182))
    (nx : Next M S k σ0 R m0 (T.length + (w.C.length + w.bs.length)) (w.C.length + w.bs.length)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hT0 : 0 + T.length ≤ w.cap := by omega
  have hch := hw.chunk
  have e15 : reg st.data .r15 = BitVec.ofNat 64 w.C.length := h.rv (r := .r15) (by simp)
  have v1 : ∀ ret, (Sym.bin .add .W64 (.load 0 528 8) (.reg .rcx)).eval (fenv m0 [] [] st.data ret) =
      w.B + BitVec.ofNat 64 w.P := fun ret ↦ ptrv (h.load (by simp)) hcx
  have hB := h.fm.blk_lt An.memB
  have hbn : (w.B + BitVec.ofNat 64 w.P).toNat = w.B.toNat + w.P := toNat_add_of_lt (by omega)
  -- The search, from one of its three entries.
  have go : ∀ st1, An M S σ0 R m0 8 σ w [(576, BitVec.ofNat 64 w.P), (520, BitVec.ofNat 64 T.length)]
      ((.r13, w.B + BitVec.ofNat 64 w.P) :: (.r15, BitVec.ofNat 64 w.C.length) :: rgL w T.length) 0 T st1.data →
      0 < w.C.length → ((0 < w.C.length ∧ reg st1.data .rcx = 0#64 ∧ st1.pc = Host.addrOf (k + 192)) ∨
      (16 ≤ w.C.length ∧ ∃ e, 0 < e ∧ e ≤ 16 ∧ reg st1.data .rax = BitVec.ofNat 64 e ∧ reg st1.data .rcx = 0#64 ∧
        st1.pc = Host.addrOf (k + 211)) ∨
      (16 ≤ w.C.length ∧ reg st1.data .rax = 0#64 ∧ reg st1.data .rcx = BitVec.ofNat 64 (w.C.length - 16) ∧
        st1.pc = Host.addrOf (k + 227))) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 := fun st1 h1 hC0 hs ↦ by
    refine nl_scan c.hp (b := w.B + BitVec.ofNat 64 w.P) (T := w.C) ⟨h1.chunk, by unfold NoWrap; omega⟩ (by omega)
      (vecKs_img c.he h1.fm.body (.inl ⟨rfl, rfl, rfl⟩)) (h1.rv (r := .r13) (by simp)) (h1.rv (r := .r15) (by simp)) hs
      (fun st2 m p2 hk hm r2 hf hfr ↦ ?_) fun st2 p2 hk hfr ↦ ?_
    · have h2 := h1.kp hk rfl rfl rfl
      refine Fm.step0 (ex' := [(576, BitVec.ofNat 64 w.P), (520, BitVec.ofNat 64 T.length)] ++ core m0 w) (j := 0) c.hp
        w260 c.he c.hS' h2.fm p2 rfl [(0, 600, 608)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun st3 l3 ↦ ?_, trivial⟩
      have h3 := ((h2.leaf hw hT0 l3 (d := 8) (rg' := (.r13, w.B + BitVec.ofNat 64 w.P) :: rgL w T.length) rfl rfl rfl
        (by simp)).add (l3.word 600 (.bin .merge .W8 (.reg .rax) (.lit 1)) (by decide) rfl rfl)).addReg (r := .r15)
            (x := BitVec.ofNat 64 (m + 1))
        ((l3.hm.regs .r15 _ rfl).trans (addv r2 rfl))
      refine at265 c hw (n := m + 1) (.inl ⟨?_, m, rfl, hm, hf, hfr⟩) (Nat.succ_pos m) hno hi hT
        (h3.sub (fun _ h ↦ List.mem_append_left _ h) (by simp)) l3.pc nx
      show BitVec.setWidth 8 (BitVec.replaceLow _ ((BitVec.ofNat 64 1).setWidth 8)) ≠ _
      rw [setWidth_replaceLow]
      decide
    · have h2 := h1.kp hk rfl rfl rfl
      refine Fm.step0 (ex' := [(576, BitVec.ofNat 64 w.P), (520, BitVec.ofNat 64 T.length)] ++ core m0 w) (j := 0) c.hp
        w255 c.he c.hS' h2.fm p2 rfl [(0, 600, 608)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun st3 l3 ↦ ?_, trivial⟩
      exact at265 c hw (n := w.C.length) (v := BitVec.ofNat 64 0) (.inr ⟨rfl, rfl, hfr, hend⟩) hC0 hno hi hT
        ((h2.leaf hw hT0 l3 (d := 8) rfl rfl rfl fun _ h ↦ h).add (l3.word 600 (.lit 0) (x := BitVec.ofNat 64 0)
            (by decide) rfl rfl)) l3.pc nx
  refine Fm.step0 (j := 0) c.hp w182 c.he c.hS' h.fm hpc rfl [(0, 576, 584)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · -- Up to a multiple of `8`.
    have h16 := (ge16 (env := fenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) (a := .reg .r15) e15
      (by omega)).2 l.hc.2.1
    obtain ⟨n, hn⟩ : ∃ n, n = (reg st1.data .rax).toNat := ⟨_, rfl⟩
    have esi : reg st1.data .rax = BitVec.ofNat 64 n := by rw [hn, ofNat_self]
    have ev : reg st1.data .rax = ((w.B + BitVec.ofNat 64 w.P + BitVec.ofNat 64 7) &&&
        BitVec.ofNat 64 18446744073709551608) - (w.B + BitVec.ofNat 64 w.P) := by
      refine (l.hm.regs .rax _ rfl).trans (sub64.trans ?_)
      rw [ev_and, add64, v1]
      rfl
    have hn7 : n ≤ 7 := by rw [hn, ev]; exact up8 (by omega) (by decide)
    have hn0 : 0 < n := by
      refine Nat.pos_of_ne_zero fun h0 ↦ of_ne (of_not_t l.hc.1) ?_
      rw [ev_and, add64, v1]
      have h1 : reg st1.data .rax = 0#64 := by rw [esi, h0]
      rw [ev] at h1
      have h2 := congrArg (· + (w.B + BitVec.ofNat 64 w.P)) h1
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h2
      exact h2
    exact go st1 (((h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h).add (l.word 576 (.reg .rcx) (by decide) rfl
      hcx)).addReg (r := .r13) ((l.hm.regs .r13 _ rfl).trans (v1 _))) (by omega)
      (.inr (.inl ⟨h16, n, hn0, by omega, esi, l.hm.regs .rcx _ rfl, l.pc⟩))
  · have h16 := (ge16 (env := fenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) (a := .reg .r15) e15
      (by omega)).2 l.hc.2.1
    exact go st1 (((h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h).add (l.word 576 (.reg .rcx) (by decide) rfl
      hcx)).addReg (r := .r13) ((l.hm.regs .r13 _ rfl).trans (v1 _))) (by omega)
      (.inr (.inr ⟨h16, l.hm.regs .rax _ rfl, (l.hm.regs .rcx _ rfl).trans (add64.trans
        ((congrArg (· + _) e15).trans (num16 h16))), l.pc⟩))
  · have h1 := of_decide_eq_true (eq64.symm.trans l.hc.1)
    rw [and64] at h1
    have h2 : w.C.length = 0 := ofNat_inj' (e15.symm.trans h1) (by omega) (by decide)
    refine at278 c hw (n := 0) (v := 0#64) (.inr ⟨rfl, h2.symm, by rw [h2]; exact Free.nil, hend⟩) hno hi (by omega)
      ((((h.leaf hw hT0 l (d := 8) (rg' := rgL w T.length) rfl rfl rfl (by simp)).addReg (r := .r15)
        (l.hm.regs .r15 _ rfl)).sub (ex' := []) (fun _ h ↦ nomatch h) fun _ h ↦ h).retext ?_)
      ((l.hm.regs .rcx _ rfl).trans hcx) (l.hm.regs .rax _ rfl) l.pc nx
    rw [List.take_zero, List.append_nil]
    exact l.bytes An.memP hT0 h.text
  · have hC0 : 0 < w.C.length := Nat.pos_of_ne_zero fun h0 ↦ ne64 l.hc.1 (by
      show reg st.data .r15 = 0
      rw [e15, h0]
      rfl)
    exact go st1 (((h.leaf hw hT0 l (d := 8) rfl rfl rfl fun _ h ↦ h).add (l.word 576 (.reg .rcx) (by decide) rfl
      hcx)).addReg (r := .r13) ((l.hm.regs .r13 _ rfl).trans (v1 _))) hC0 (.inl ⟨hC0, l.hm.regs .rcx _ rfl, l.pc⟩)

end

end

end ProverAsm.Runtime.Topo.Mount
