module

public import ProverAsm.Runtime.X64.Topology.Mount.Opts
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: the mount found

From `687`, a line of a cgroup v1 `cpu` hierarchy: the mount's root is stripped of its `/`; if the group's path starts
with it, the rest of the path and a copy of the mount point are the result (`at764`), else the next line follows.
`hord`: the mount point has a byte other than `/` and `.` (`mount_ok`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

public section

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {i s2 s3 s4 : Nat} {T : List UInt8} {st : MachineState}

/-- **From `774`**: the mount point's copy, `n` bytes at `q`, and the rest of the path are the result. -/
theorem at774 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) {q x : BitVec 64} {n i' j' : Nat} (hn0 : 0 < n)
    (h : Fm rt S σ0 R m0 8 σ (bufBlk q n ++ w.L) ([(576, x)] ++ core m0 w) st.data)
    (hv : VecAt st.data.dmem (fb m0 + BitVec.ofNat 64 408) q n n) (hq : PathBack.PathOrd st.data.dmem q n)
    (hij : i' ≤ j') (hj : j' ≤ (reg m0 .rdx).toNat) (hbx : reg st.data .rbx = reg m0 .rsi + BitVec.ofNat 64 i')
    (hx : x.toNat = j' - i') (hpc : st.pc = Host.addrOf (k + 774)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  rw [bufBlk, ite_eq_right (by omega)] at h
  have hmem : (q, n) ∈ [(q, n)] ++ w.L := List.mem_cons_self
  have hlt := h.blk_lt hmem
  obtain ⟨v1, v2, v3, v4⟩ := hv
  rw [addr_add] at v2 v3
  have h' := ((h.add v2).add (o := 424) (x := BitVec.ofNat 64 n) (by rw [nlit (by omega)]; exact v3)).add
    (o := 408) (x := BitVec.ofNat 64 n) (by rw [nlit (by omega)]; exact v1)
  refine Fm.step (ex' := [(512, w.p)]) (j := 0) c.hp w774 c.he c.hS' h' [(reg m0 .rdi, 40)] [] hpc rfl rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr
      subst hr
      exact c.he.out_win h.body.kept) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) trivial trivial
    (fun _ h ↦ nomatch h) ⟨alias0 (h'.fr.load (x := reg m0 .rdi) (by simp)), trivial⟩ [(1, 0, 40)] (by decide +kernel)
        rfl (by simp) rfl
    (fun r hr p hp ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact Ent.out_in hp) ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have o0 := l.out 0 (.load 0 408 8) (by decide) rfl (h'.fr.load (x := BitVec.ofNat 64 n) (by simp))
    have o1 := l.out 8 (.load 0 416 8) (by decide) rfl (h'.fr.load (x := q) (by simp))
    have o2 := l.out 16 (.load 0 424 8) (by decide) rfl (h'.fr.load (x := BitVec.ofNat 64 n) (by simp))
    have o3 := l.out 24 (.reg .rbx) (by decide) rfl hbx
    have o4 := l.out 32 (.load 0 576 8) (by decide) rfl (h'.fr.load (x := x) (by simp))
    rw [nlit (by omega)] at o0 o2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at o0
    rw [hx] at o4
    have hkq : ∀ y < n, st1.data.dmem.get? (q + BitVec.ofNat 64 y) = st.data.dmem.get? (q + BitVec.ofNat 64 y) :=
      fun y hy ↦ l.zone _ (h.body.zone _ ⟨_, hmem, Hrk.inRange_at (h.blkRd hmem).2 hy⟩)
    refine end733 c (B := w.B) (p := w.p) (cap := w.cap) (gv := [(q, n)]) (l.fm 8 rfl rfl) ?_
      ((l.hm.regs .rbx _ rfl).trans (h'.fr.load (by simp)))
      (.inr ⟨q, n, i', j', rfl, by omega, ⟨o0, o1, o2, Nat.le_refl n⟩, ?_, hij, hj, o3, o4⟩) l.pc
    · exact (List.perm_append_comm (l₁ := [(q, n)]) (l₂ := w.L)).trans (List.Perm.swap _ _ _)
    · obtain ⟨y, hy, y1, y2⟩ := hq
      refine ⟨y, hy, ?_⟩
      unfold PathBack.bt at y1 y2 ⊢
      rw [hkq y hy]
      exact ⟨y1, y2⟩
  · refine absurd (of_not_f l.hc.1) (Bool.eq_false_iff.mp ?_)
    exact cap_ne' hw (h.blk_lt (List.mem_cons_of_mem _ An.memP)).1 (h'.fr.load (by simp))

/-- **From `758`**: the rest of the path behind the root, and a copy of the mount point. -/
theorem at758 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) (h3 : s3 + 1 < s4)
    (h4 : s4 < T.length) {r v : BitVec 64} {o' u : Nat} (hr : r = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 o')
    (hv : v.toNat = u) (hu : o' + u ≤ T.length)
    (hord : ∃ y, s3 + 1 ≤ y ∧ y < s4 ∧ ∃ b, T[y]? = some b ∧ b ≠ 47 ∧ b ≠ 46)
    (h : An M S σ0 R m0 8 σ w [(600, v)] ((.r14, r) :: rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st.data)
    (hpc : st.pc = Host.addrOf (k + 758)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  refine Fm.step0 (j := 764) c.hp w758 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := h.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h
  have a1 : reg st1.data .rdi = reg m0 .rsi := (l.hm.regs .rdi _ rfl).trans (h.load (by simp))
  have a2 : reg st1.data .rsi = reg m0 .rdx := (l.hm.regs .rsi _ rfl).trans (h.load (by simp))
  have a3 : reg st1.data .rdx = r := (l.hm.regs .rdx _ rfl).trans (h.rv (r := .r14) (by simp))
  have a4 : reg st1.data .rcx = v := (l.hm.regs .rcx _ rfl).trans (h.load (by simp))
  refine Eventually.bind (stop_apply (c.hD.strip (M.with w.fd w.bs) σ) l.pc.1 ⟨h1.ok c.he c.hS, by
    rw [a1, a2]; exact h1.fm.cb c.he c.hS c.he.path, by
    rw [a3, a4, hv, hr]; exact h1.cb c.he c.hS hT hu⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, ef, hres⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  obtain ⟨p3, h5⟩ := h1.call c.he c.hS hw hT l.pc.2 p1 p2 ef rfl rfl
  have e12 : reg st2.data .r12 = BitVec.ofNat 64 s4 := h5.rv (r := .r12) (by simp)
  have e13 : reg st2.data .r13 = BitVec.ofNat 64 (s3 + 1) := h5.rv (r := .r13) (by simp)
  have e15 : reg st2.data .r15 = w.p + BitVec.ofNat 64 i := h5.rv (r := .r15) (by simp)
  refine Fm.step0 (ex' := core m0 w) (j := 774) c.hp w764 c.he c.hS' h5.fm p3 rfl [(0, 0, 8), (0, 576, 584)]
    (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) rfl
    ⟨fun st3 l3 ↦ (h5.leaf (ex' := []) hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l3.pc,
      fun st3 l3 ↦ ?_, trivial⟩
  rcases hres with h0 | ⟨i', j', hij, hj, r1, r2⟩
  · exact absurd l3.hc.1 (rax0 h0)
  rw [a1] at r1
  rw [a2] at hj
  have h6 := (h5.leaf (ex' := []) hw hT l3 (d := 0) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).add
    (l3.word 576 (.reg .rdx) (x := reg st2.data .rdx) (by decide) rfl rfl)
  have b1 : reg st3.data .rdi = fb m0 + BitVec.ofNat 64 408 := (l3.hm.regs .rdi _ rfl).trans
    (eval_ptr (sz := fsz + 8) rfl 408)
  have b2 : reg st3.data .rsi = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (s3 + 1) :=
    (l3.hm.regs .rsi _ rfl).trans (ptrv' e15 e13)
  have b3 : (reg st3.data .rdx).toNat = s4 - (s3 + 1) := (congrArg BitVec.toNat (Eq.trans (l3.hm.regs .rdx _ rfl)
    (subv (n := s3 + 1) e12 e13 (by omega)))).trans (nlit (by omega))
  have ho := h6.fm.outOk c.he c.hS (o := 408) (n := 24) (by decide) (by decide) (by decide)
  refine Eventually.bind (stop_apply (c.hD.toVec σ) l3.pc.1 ⟨h6.fm.callOk c.he c.hS (L' := w.L) (List.Perm.refl _), by
    rw [b1]; exact ho.1, by rw [b2, b3]; exact h6.cb c.he c.hS hT (by omega)⟩) fun st4 hq ↦ ?_
  rcases hq with ⟨g1, g2, σ', q, ef', hvec, hcp⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  rw [b1, b3] at ef' hvec
  rw [b1, b2, b3] at hcp
  have b := h6.fm.retF c.he c.hS l3.pc.2 g1 g2 (a := 408) (n := 24) ef' (List.Perm.refl _) (fun _ h ↦ h) rfl
    (by decide) (by decide) rfl
  refine at774 c hw (q := q) (x := reg st2.data .rdx) (i' := i') (j' := j') (by omega) b.fm hvec ?_ hij hj
    ((b.sv .rbx rfl).trans ((l3.hm.regs .rbx _ rfl).trans r1)) r2 b.pc
  obtain ⟨y, y1, y2, x', y3, y4, y5⟩ := hord
  have hap : Apart (fb m0 + BitVec.ofNat 64 408) 24 (w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (s3 + 1))
      (s4 - (s3 + 1)) := by
    rw [addr_add]
    exact h6.fm.frame_apart c.he c.hS' (by decide) (by decide) An.memP (by omega) (by omega)
  have h7 := hcp hap
  rw [bytesOf_part h6.text (by omega)] at h7
  have hy : st4.data.dmem.get? (q + BitVec.ofNat 64 (y - (s3 + 1))) = some x' := by
    have hl : y - (s3 + 1) < (part T (s3 + 1) (s3 + 1 + (s4 - (s3 + 1)))).length := by
      rw [part, List.length_take, List.length_drop]
      omega
    rw [h7 _ hl]
    simp only [part, List.getElem_take, List.getElem_drop]
    rw [← y3, List.getElem?_eq_getElem (show y < T.length by omega)]
    exact congrArg some (getElem_congr_idx (by omega))
  refine ⟨y - (s3 + 1), by omega, ?_⟩
  unfold PathBack.bt
  rw [hy]
  exact ⟨fun h0 ↦ y4 (UInt8.toNat_inj.mp h0), fun h0 ↦ y5 (UInt8.toNat_inj.mp h0)⟩

/-- **From `687`**: the root without its `/`, which the path has to start with. -/
theorem at687 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) (h2 : s2 + 1 ≤ s3)
    (h3 : s3 + 1 < s4) (h4 : s4 < T.length)
    (hord : ∃ y, s3 + 1 ≤ y ∧ y < s4 ∧ ∃ b, T[y]? = some b ∧ b ≠ 47 ∧ b ≠ 46)
    (h : An M S σ0 R m0 8 σ w (exR w (w.p + BitVec.ofNat 64 i) s2 s3) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T
        st.data)
    (hpc : st.pc = Host.addrOf (k + 687)) (back : BackTo M S k σ0 R m0 σ w i T) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  refine Fm.step0 (j := 693) c.hp w687 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, trivial⟩
  have h1 := h.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h
  have a1 : reg st1.data .rdi = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (s2 + 1) :=
    (l.hm.regs .rdi _ rfl).trans (h.load (by simp))
  have a2 : (reg st1.data .rsi).toNat = s3 - (s2 + 1) := (congrArg BitVec.toNat (Eq.trans (l.hm.regs .rsi _ rfl)
    (h.load (x := BitVec.ofNat 64 (s3 - (s2 + 1))) (by simp)))).trans (nlit (by omega))
  have a3 : reg st1.data .rdx = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.215").toBitVec :=
    l.hm.regs .rdx _ rfl
  have a4 : (reg st1.data .rcx).toNat = 1 := by
    rw [show reg st1.data .rcx = BitVec.ofNat 64 1 from l.hm.regs .rcx _ rfl, nlit (by decide)]
  refine Eventually.bind (stop_apply (c.hD.strip (M.with w.fd w.bs) σ) l.pc.1 ⟨h1.ok c.he c.hS, by
    rw [a1, a2]; exact h1.cb c.he c.hS hT (by omega), by
    rw [a3, a4]; exact h1.fm.cb c.he c.hS (c.he.img_cb (callee_img (by decide +kernel)))⟩) fun st2 hq ↦ ?_
  rcases hq with ⟨p1, p2, ef, hres⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  obtain ⟨p3, h5⟩ := h1.call c.he c.hS hw hT l.pc.2 p1 p2 ef rfl rfl
  refine Fm.step0 (ex' := [(576, BitVec.ofNat 64 w.P)] ++ core m0 w) (j := 702) c.hp w693 c.he c.hS' h5.fm p3 rfl
    [(0, 0, 8), (0, 600, 608)] (by decide +kernel) rfl
    (fun q hq ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) rfl
    ⟨fun st3 l3 ↦ (h5.leaf hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l3.pc,
      fun st3 l3 ↦ ?_, trivial⟩
  rcases hres with h0 | ⟨i', j', hij, hj, r1, r2⟩
  · exact absurd l3.hc.1 (rax0 h0)
  rw [a1, addr_add] at r1
  rw [a2] at hj
  have h6 := ((h5.leaf hw hT l3 (d := 0) rfl rfl rfl fun _ h ↦ h).addReg (r := .r14) ((l3.hm.regs .r14 _ rfl).trans
      r1)).add
    (l3.word 600 (.reg .rdx) (x := reg st2.data .rdx) (by decide) rfl rfl)
  have b1 : reg st3.data .rdi = reg m0 .rsi := (l3.hm.regs .rdi _ rfl).trans (h5.load (by simp))
  have b2 : reg st3.data .rsi = reg m0 .rdx := (l3.hm.regs .rsi _ rfl).trans (h5.load (by simp))
  have b3 : reg st3.data .rdx = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (s2 + 1 + i') :=
    (l3.hm.regs .rdx _ rfl).trans r1
  have b4 : (reg st3.data .rcx).toNat = j' - i' := (congrArg _ (l3.hm.regs .rcx _ rfl)).trans r2
  refine Eventually.bind (stop_apply (c.hD.starts (M.with w.fd w.bs) σ) l3.pc.1 ⟨h6.ok c.he c.hS, by
    rw [b1, b2]; exact h6.fm.cb c.he c.hS c.he.path, by
    rw [b3, b4]; exact h6.cb c.he c.hS hT (by omega)⟩) fun st4 hq ↦ ?_
  rcases hq with ⟨g1, g2, ef', -, -⟩ | hq
  rotate_left
  · exact .done _ (.inr hq)
  obtain ⟨g3, h7⟩ := h6.call c.he c.hS hw hT l3.pc.2 g1 g2 ef' rfl rfl
  refine Fm.step0 (j := 0) c.hp w702 c.he c.hS' h7.fm g3 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st5 l5 ↦ ?_, fun st5 l5 ↦ ?_, trivial⟩
  · exact at758 c hw hT h3 h4 (v := reg st2.data .rdx) rfl r2 (by omega) hord
      ((h7.leaf hw hT l5 (d := 8) rfl rfl rfl fun _ h ↦ h).sub (fun q hq ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        exact List.mem_cons_self) fun _ h ↦ h) l5.pc
  · exact back st5 l5.pc ((l5.hm.regs .rcx _ rfl).trans (h7.load (by simp)))
      ((h7.leaf hw hT l5 (d := 8) (rg' := [(.rbx, _)]) rfl rfl rfl (by simp)).sub (fun _ h ↦ nomatch h) fun _ h ↦ h)

/-- **From `343`**: a trimmed line is searched. The way back is the next line's. -/
theorem at343_end (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) (hg : Good T)
    {y x g h' : BitVec 64} (hsm : Small x g h')
    (h : An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) T.length 0 y x g h') (rg0 w T) i T st.data)
    (h11 : reg st.data .r11 = w.p + BitVec.ofNat 64 i) (hax : reg st.data .rax = 0#64)
    (hpc : st.pc = Host.addrOf (k + 343)) (back : BackTo M S k σ0 R m0 σ w i T) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine at343 c hw hT h h11 hax hpc (fun st1 s0 s1 s2 s3 s4 f m4 p1 d1 h1 ↦ ?_) fun st1 p1 d1 h1 b1 ↦
    at594' c hw hT h1 p1 d1 b1
  refine at594 c hw hT h1 hsm m4 p1 d1 back fun st2 e1 e2 t p2 r h2 r2 ↦ ?_
  have l3 := f.l3
  have l4 := f.l4
  have le := r.l1
  refine at612 c hw hT (O := e1 + 1) (N := T.length - (e1 + 1)) (by omega) l3 back h2 p2
    fun st3 hax' p3 hcpu h3 ↦ ?_
  have ht := r2 hax'
  have hord := mount_ok hg f.h0 f.f0 f.h1 f.l1 f.f1 f.h2 f.l2 f.f2 f.h3 f.l3 f.f3 f.h4 f.l4 f.f4 r.g1 r.k1 r.b1 r.g2
      r.k2
    r.l2 r.b2 (ty := [99, 103, 114, 111, 117, 112]) (by decide +kernel)
    (r.t.imp (fun ⟨e3, t1, t2, t3, t4, t5⟩ ↦ ⟨e3, t1, t2, t3, t4, t5 ▸ ht⟩) fun ⟨t1, t2⟩ ↦ ⟨t1, t2 ▸ ht⟩)
    (by rwa [show "cpu".toUTF8.toList = cpu by decide +kernel])
  obtain ⟨y, y1, y2, _⟩ := id hord
  exact at687 c hw hT l3 (by omega) m4 hord h3 p3 back

end

end

end ProverAsm.Runtime.Topo.Mount
