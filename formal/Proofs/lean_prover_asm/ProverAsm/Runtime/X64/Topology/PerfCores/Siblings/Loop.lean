module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Read
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Walks

/-!
# The loop over the CPUs

`siblings_run`: the segment `siblings` of `perf_cores` (`PerfCores/Segments.lean`), from the CPUs' list at `2374` to
`2605` with every CPU done: each CPU's `thread_siblings_list` is read and its trimmed text inserted into the set.

- `e2454_run`: the key is hashed, and the set grows if it has no room.
- `e2572_run`: the file's string is freed.
- `cpu_run`: one CPU.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (ofNat_self)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {P : Pm} {K : Ky} {i : Nat} {st : MachineState}

/-- **The hash and the room**, from `2454`. -/
theorem e2454_run (hp : NativeRustcX64.Placed code k) (hh : HashOneSpec S') (hre : SetRehashSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : Kk rt S σ0 tb R m0 P K st.data) (hpc : st.pc = Host.addrOf (k + 2454)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2465) ∧ (∃ σ ctrl t, 1 ≤ t.growth ∧
      Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (rex P K) st'.data) ∧ reg st'.data .rbx = K.ks ∧ reg st'.data .rbp = K.l ∧
        reg st'.data .r14 = P.q + BitVec.ofNat 64 (8 * K.i)) ∨ TopoOut rt st') st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, ctrl, t, hH⟩, hbx, hbp, h14⟩ := h
  have hsip : (sipInitLabel, 32) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel
  have hsub : ∀ q ∈ rex P K, q ∈ rex P K := fun _ h ↦ h
  refine hH.step (j := 2462) (ex' := rex P K) hp w2454 he hS1 [] hpc (by decide +kernel) rfl ⟨rfl, trivial⟩
    (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (by decide +kernel) rfl hsub
    (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hH1 := hH.leaf he h1 0 rfl
  have r1 := leaf_regs h1 [.rbx, .rbp, .r14] (by decide +kernel)
  have adx : reg st1.data .rdx = K.ks := (h1.hm.regs .rdx (.reg .rbx) rfl).trans hbx
  have acx : reg st1.data .rcx = K.l := (h1.hm.regs .rcx (.reg .rbp) rfl).trans hbp
  have hcp := hH1.cr.callPre he hS
  refine Eventually.bind (Spec.apply hh h1.pc.1 ⟨hcp.1.1, hcp.2.1, by
    rw [adx, acx]
    exact readOk_of (buf_at hH1.cr he hS (fun b hb ↦ mem_besides (List.mem_append_left _ hb)) (Nat.le_refl _)),
    readOk_of (img_at (hH1.cr.keysAt he hS) hsip)⟩) fun st2 ⟨g1, g2, g3, g4⟩ ↦ ?_
  have hH2 := hH1.quiet he hS (eff_scratch hcp g3 g4) g2 (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl
    (by decide +kernel)
  have r2 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg st2.data r = reg st.data r := fun r hr ↦ (g3.2.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl)).trans (r1 r hr)
  have e344 : (Sym.load 0 344 8).eval (cenv m0 [] [] st2.data (Host.addrOf (k + 2586)).toBitVec) =
      BitVec.ofNat 64 t.growth := hH2.loadS (by simp)
  have hgl := hH2.small.2.1
  refine hH2.step (j := 2586) (ex' := rex P K) hp w2462 he hS1 [] (g1.trans h1.pc.2) (by decide +kernel) rfl
    ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (by decide +kernel)
    rfl hsub (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
    ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · -- No room: the set grows.
    have hg0 : t.growth = 0 := by
      have h4 := congrArg BitVec.toNat (e344.symm.trans (of_decide_eq_true (eq64.symm.trans h3.hc.1)))
      rw [nlit hgl] at h4
      exact h4
    have hH3 := hH2.leaf he h3 0 rfl
    have r3 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg st3.data r = reg st.data r := fun r hr ↦
      (leaf_regs h3 [.rbx, .rbp, .r14] (by decide +kernel) r hr).trans (r2 r hr)
    have adi : reg st3.data .rdi = setAddr m0 := h3.hm.regs .rdi _ rfl
    have hP : (strB t t.fullList ++ (setBlk ctrl t ++ K.L P)).Perm (setBlk ctrl t ++ (strB t t.fullList ++ K.L P)) :=
      List.perm_append_comm_assoc _ _ _
    refine Eventually.bind (stop_apply (hre σ ctrl t) h3.pc.1 ⟨hH3.cr.callOk he hS hP, by
      rw [adi]
      exact hH3.cr.outOk he hS (by decide) (by decide), fun j hj hq ↦ ?_, by rw [adi]; exact hH3.setIn, hH3.ok, hg0,
      fun s hs ↦ ?_, img_at (hH3.cr.keysAt he hS) hsip, fun i hi ⟨b, hb, hq⟩ ↦
        (he.img_still (topoReads_lab hsip) (inRange_at (he.img.1 _ (topoReads_lab hsip)).2.1 hi)).1
          (hH3.cr.body.zone _ ⟨b, hP.mem_iff.mpr (List.mem_append_left _ hb), hq⟩)⟩) fun st4 h4 ↦ ?_
    · rw [adi, addr_add] at hq
      obtain ⟨b, hb, hb'⟩ := hq
      exact zone_off_stack he.pre no_blk (frame_scr he.stk hS1 (show 328 + j < fsz + 8 by
        have hfz : fsz = 832 := rfl
        omega)) (hH3.cr.body.zone _ ⟨b, hP.mem_iff.mpr (List.mem_append_left _ hb), hb'⟩)
    · obtain ⟨e, hef, rfl⟩ := List.mem_map.mp hs
      have hin : ∀ b ∈ bufBlk (t.key e).ptr (t.key e).cap, b ∈ strB t t.fullList := fun b hb ↦
        List.mem_flatMap.mpr ⟨e, hef, hb⟩
      rw [← rest_zero] at hef
      obtain ⟨hem, hff, -⟩ := mem_rest.mp hef
      have h0 : t.mask ≠ 0 := fun h0 ↦ by
        have h1 := hH3.ok.growth
        rw [hg0, h0, show capOf 0 = 0 from rfl, hH3.ok.items] at h1
        have h2 : e ∈ t.fullList := by rw [← rest_zero]; exact hef
        rw [List.length_eq_zero_iff.mp (show t.fullList.length = 0 by
          have : t.count none = t.fullList.length := rfl
          omega)] at h2
        exact nomatch h2
      obtain ⟨-, -, -, hle⟩ := (hH3.tab h0).1.elems e (by omega) hff
      refine ⟨buf_at hH3.cr he hS (fun b hb ↦ List.mem_append_left _ (hin b hb)) hle, fun j hj hq ↦ ?_⟩
      rw [(hH3.tbl h0).setBlk_eq] at hq
      have hcap : (t.key e).cap ≠ 0 := by omega
      have hm : ((t.key e).ptr, (t.key e).cap) ∈ bufBlk (t.key e).ptr (t.key e).cap := by
        rw [bufBlk, ite_eq_right hcap]
        exact List.mem_singleton_self _
      exact blk_not hH3.cr (hH3.permT h0) (inBlks_single.mp hq) ⟨_, List.mem_append_left _ (hin _ hm),
        inRange_at (hH3.cr.blkRd (List.mem_append_left _ (hin _ hm))).2 (Nat.lt_of_lt_of_le hj hle)⟩
    rcases h4.symm with h4 | ⟨g5, g6, σ', ctrl', t', ef, hat, hok, hgr, hperm⟩
    · exact .done _ (.inr h4)
    rw [adi] at ef hat
    have hC := hH3.cr.call he hS ef g6 hP (fun _ hq ↦ .inl (frame_ok he hS1 (by decide) hq)) (ex' := rex P K)
      (fun _ h ↦ List.mem_append_left _ h) (by
        show ([744, 16, 248, 152, 200, 56, 64, 104] ++ pu.map Prod.snd ++ [fsz]).all
          (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
        decide +kernel)
      (frame_miss' he hS1 (by decide) (by decide) (by
        show missOk ([744, 16, 248, 152, 200, 56, 64, 104] ++ pu.map Prod.snd ++ [fsz]) _ = true
        decide +kernel))
    have hP' : (setBlk ctrl' t' ++ (strB t t.fullList ++ K.L P)).Perm
        (strB t' t'.fullList ++ (setBlk ctrl' t' ++ K.L P)) := by
      have h5 := hperm.symm.flatMap_right fun s ↦ bufBlk s.ptr s.cap
      rw [← strB_strs, ← strB_strs] at h5
      exact (List.perm_append_comm_assoc _ _ _).trans (h5.append_right _)
    have hH4 : Hs rt S σ0 tb R m0 8 σ' ctrl' t' (K.L P) (rex P K) st4.data :=
      .of_in ⟨hC.body.leak (tk := []) hP', hC.fr, hC.rnd⟩ hat.setIn hok
    have r4 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg st4.data r = reg st.data r := fun r hr ↦ (ef.post.1.1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)).trans (r3 r hr)
    refine hH4.step (j := 0) (ex' := rex P K) hp w2586 he hS1 [] (g5.trans h3.pc.2) (by decide +kernel) rfl
      ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [] (by decide +kernel) rfl
      hsub (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel) ⟨fun st5 h5 ↦ ?_, trivial⟩
    have r5 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg st5.data r = reg st.data r := fun r hr ↦
      (leaf_regs h5 [.rbx, .rbp, .r14] (by decide +kernel) r hr).trans (r4 r hr)
    exact .done _ (.inl ⟨h5.pc, ⟨σ', ctrl', t', hgr, hH4.leaf he h5 8 rfl⟩, (r5 .rbx (by simp)).trans hbx,
      (r5 .rbp (by simp)).trans hbp, (r5 .r14 (by simp)).trans h14⟩)
  · have hg0 : t.growth ≠ 0 := fun h0 ↦
      of_decide_eq_false (eq64.symm.trans h3.hc.1) (e344.trans (by rw [h0]; rfl))
    have r3 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg st3.data r = reg st.data r := fun r hr ↦
      (leaf_regs h3 [.rbx, .rbp, .r14] (by decide +kernel) r hr).trans (r2 r hr)
    exact .done _ (.inl ⟨h3.pc, ⟨σ, ctrl, t, by omega, hH2.leaf he h3 8 rfl⟩, (r3 .rbx (by simp)).trans hbx,
      (r3 .rbp (by simp)).trans hbp, (r3 .r14 (by simp)).trans h14⟩)

/-- **The file's string is freed**, from `2572`. -/
theorem e2572_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Dn rt S σ0 tb R m0 P K st.data) (hpc : st.pc = Host.addrOf (k + 2572)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2387) ∧
      Cp rt S σ0 tb R m0 P K.i [] [] st'.data) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨⟨σ, ctrl, t, hH⟩, h15, hbx, h14⟩ := h
  refine hH.step (j := 2580) (ex' := P.ex) hp w2572 he hS1 [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hH.cr.body.at_ hl) ⟨rfl, trivial⟩ (fun w hw ↦ by
      rw [List.mem_singleton] at hw; subst hw
      exact slot_known hH.cr.body.at_ hl) trivial trivial [(0, 0, 8)] (by decide +kernel) rfl
    (fun _ h ↦ .tail _ (.tail _ (.tail _ h))) (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hk : Rk m0 P K.i st1.data := ⟨(h1.hm.regs .r14 (.reg .r14) rfl).trans h14,
      (h1.hm.regs .r12 (.load 0 744 8) rfl).trans (hH.load (.head _)), h1.hm.regs .rbp _ rfl,
      (h1.hm.regs .r13 (.load 0 200 8) rfl).trans (hH.load (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      (h1.hm.regs .rbx (.reg .rbx) rfl).trans hbx⟩
  · have h0 : K.c = 0 := h15.symm.trans (zero64 h1.hc.1)
    have hs1 := hH.leaf he h1 8 rfl
    rw [Ky.Lf, show bufBlk K.p K.c.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hs1
    exact .done _ ⟨h1.pc, ⟨σ, ctrl, t, hs1⟩, hk⟩
  · have h0 : K.c.toNat ≠ 0 := fun h0 ↦ ne64 h1.hc.1 (h15.trans (BitVec.eq_of_toNat_eq h0))
    refine Eventually.bind ((hH.leaf he h1 0 rfl).free hfr he hS h1.pc ((h1.hm.regs .rdi (.load 0 248 8) rfl).trans
      (hH.load (.tail _ (.tail _ (.head _))))) (n := K.c.toNat) (Lx' := P.L) (by
        rw [Ky.Lf, show bufBlk K.p K.c.toNat = [(K.p, K.c.toNat)] from ite_eq_right h0])
      (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel)) fun st2 ⟨g1, ⟨σ2, hH2⟩, g2, _⟩ ↦ ?_
    refine hH2.step (j := 0) (ex' := P.ex) hp w2580 he hS1 [] g1 (by decide +kernel) rfl ⟨rfl, trivial⟩
      (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
      (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel) ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact .done _ ⟨h3.pc, ⟨σ2, ctrl, t, hH2.leaf he h3 8 rfl⟩,
      (hk.call g2).next (leaf_regs h3 _ (by decide +kernel))⟩

end

/-- **The calls of the loop**: the path, the file, the text's trim, the key's block and copy, its hash, the table's
growth, the comparison, `free`. -/
structure Calls [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  format : CpuFormatSpec rt S
  read : ReadStrSpec rt S tb
  trim : TrimSpec trimParallelLabel rt S
  alloc : RustAllocSpec rt S
  memcpy : MemcpySpec rt S
  hash : HashOneSpec S
  rehash : SetRehashSpec rt S
  bcmp : BcmpSpecDf S
  free : FreeSpec rt S

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {P : Pm} {i : Nat} {st : MachineState}

/-- **One CPU**, from `2391` to `2387`. -/
theorem cpu_run (hp : NativeRustcX64.Placed code k) (hc : Calls rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hi : i < P.n) (hn : P.n ≤ P.cap.toNat) (h : Cp rt S σ0 tb R m0 P i [] [] st.data)
    (hpc : st.pc = Host.addrOf (k + 2391)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2387) ∧
      Cp rt S σ0 tb R m0 P i [] [] st'.data) ∨ TopoOut rt st') st := by
  refine Eventually.bind (e2391_run hp hc.format he hS hi hn h hpc) fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, c, p, l, c0, hl, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (e2402_run hp hc.read he hS hl h1 g1) fun s2 h2 ↦ ?_
  rcases h2 with ⟨g2, h15, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine Eventually.bind (e2407_run hp hc.free he hS c0 h15 h2 g2) fun s3 ⟨g3, h3⟩ ↦ ?_
  refine Eventually.bind (e2411_run hp hc.trim he hS h3 g3) fun s4 h4 ↦ ?_
  rcases h4 with h4 | ⟨g4, c', p', h4, j, hax, hj⟩ | h4
  · exact .done _ (.inl h4)
  swap
  · exact .done _ (.inr h4)
  refine Eventually.bind (e2420_run hp hc.alloc hc.memcpy he hS h4 hax hj g4) fun s5 h5 ↦ ?_
  rcases h5 with ⟨g5, ks, l', h5⟩ | h5
  swap
  · exact .done _ (.inr h5)
  refine Eventually.bind (e2454_run hp hc.hash hc.rehash he hS h5 g5) fun s6 h6 ↦ ?_
  rcases h6 with ⟨g6, ⟨σ, ctrl, t, hr, h6⟩, a1, a2, a3⟩ | h6
  swap
  · exact .done _ (.inr h6)
  refine Eventually.bind (insert_run hp hc.bcmp hc.free he hS hr h6 a1 a2 a3 g6) fun s7 ⟨g7, h7⟩ ↦ ?_
  exact (e2572_run hp hc.free he hS h7 g7).mono fun _ ↦ .inl

/-- Every CPU done: the end. -/
theorem to_end (hs : ∃ σ ctrl t, Hs rt S σ0 tb R m0 8 σ ctrl t P.L [(56, P.sp), (64, P.cnt), (104, P.sc)] st.data)
    (hc : CountOk P.cnt) (hbx : reg st.data .rbx = P.q) (h13 : reg st.data .r13 = P.cap)
    (hpc : st.pc = Host.addrOf (k + 2605)) : SiblingsEnd rt S k σ0 tb R m0 st :=
  let ⟨_, _, _, h⟩ := hs
  .inl ⟨P.sp, P.sc, P.cnt, P.cap, P.q, hpc, h.held, hc, hbx, h13⟩

/-- **The CPUs left**, from `2391`. -/
theorem cpus_run (hp : NativeRustcX64.Placed code k) (hc : Calls rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hcnt : CountOk P.cnt) (hi : i < P.n) (hn : P.n ≤ P.cap.toNat) (h : Cp rt S σ0 tb R m0 P i [] [] st.data)
    (hpc : st.pc = Host.addrOf (k + 2391)) :
    Eventually (step1 Host.exe) (SiblingsEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  refine NativeRustcX64.Sym.loop (fun μ s ↦ ∃ i, i < P.n ∧ μ = P.n - i ∧ s.pc = Host.addrOf (k + 2391) ∧
    Cp rt S σ0 tb R m0 P i [] [] s.data) ?_ ⟨i, hi, rfl, hpc, h⟩
  rintro μ s ⟨i, hi, rfl, hs, h⟩
  refine Eventually.bind (cpu_run hp hc he hS hi hn h hs) fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, ⟨σ, ctrl, t, hH⟩, hk⟩ | h1
  swap
  · exact .done _ (.inl (.inr h1))
  have hbl : wordsBlk P.q P.cap.toNat = [(P.q, 8 * P.cap.toNat)] := ite_eq_right (by omega)
  have hcl := hH.cr.blk_lt (p := P.q) (n := 8 * P.cap.toNat) (mem_besides (by
    show _ ∈ wordsBlk P.q P.cap.toNat ++ _
    rw [hbl]
    exact List.mem_cons_self))
  have e14 : (Sym.bin .add .W64 (.lit 8) (.reg .r14)).eval (cenv m0 [] [] s1.data (Host.addrOf (k + 0)).toBitVec) =
      P.q + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [add64]
    show BitVec.ofNat 64 8 + reg s1.data .r14 = _
    rw [hk.r14, BitVec.add_comm, addr_add]
    congr 2
  refine hH.step (j := 0) (ex' := P.ex) hp w2387 he hS1 [] g1 (by decide +kernel) rfl ⟨rfl, trivial⟩
    (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := [152, 200, 56, 64, 104]) rfl (by decide +kernel) ⟨fun s2 h2 ↦ ?_, fun s2 h2 ↦ ?_, trivial⟩
  · exact .done _ (.inl (to_end ⟨σ, ctrl, t, (hH.leaf he h2 8 rfl).sub fun _ h ↦ .tail _ (.tail _ h)⟩ hcnt
      ((h2.hm.regs .rbx (.reg .rbx) rfl).trans hk.rbx) ((h2.hm.regs .r13 (.reg .r13) rfl).trans hk.r13) h2.pc))
  · have hne : i + 1 ≠ P.n := fun e ↦ by
      refine of_decide_eq_false (eq64.symm.trans h2.hc.1) (e14.trans ?_)
      rw [e]
      exact hk.r12.symm
    exact .done _ (.inr ⟨P.n - (i + 1), by omega, i + 1, by omega, rfl, h2.pc, ⟨σ, ctrl, t, hH.leaf he h2 8 rfl⟩,
      ⟨(h2.hm.regs .r14 (.bin .add .W64 (.lit 8) (.reg .r14)) rfl).trans e14,
        (h2.hm.regs .r12 (.reg .r12) rfl).trans hk.r12, (h2.hm.regs .rbp (.reg .rbp) rfl).trans hk.rbp,
        (h2.hm.regs .r13 (.reg .r13) rfl).trans hk.r13, (h2.hm.regs .rbx (.reg .rbx) rfl).trans hk.rbx⟩⟩)

end

/-- **The loop over the CPUs**: `perf_cores`' segment `siblings`. -/
theorem siblings_run [Host] {rt : Runtime} {S S' k : Nat} {tb : BitVec 64} (hp : NativeRustcX64.Placed code k) (hc : Calls rt S' tb)
    (hS : fsz + S' ≤ S) : Seg rt S tb (fun σ0 R m0 ↦ SiblingsStart rt S k σ0 tb R m0)
      (fun σ0 R m0 ↦ SiblingsEnd rt S k σ0 tb R m0) := by
  rintro σ0 R m0 he - st ⟨sp, sc, cnt, cap, q, hpc, h, hle, hcnt⟩
  have hS1 : fsz ≤ S := by omega
  obtain ⟨σ, ctrl, t, hH⟩ := Hs.of_held h
  have e72 : (Sym.load 0 72 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = cap :=
    hH.load (.tail _ (.head _))
  have e80 : (Sym.load 0 80 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = q :=
    hH.load (.tail _ (.tail _ (.head _)))
  refine hH.step (j := 0) (ex' := [(56, sp), (64, cnt), (104, sc)]) hp w2374 he hS1 [] hpc (by decide +kernel) rfl
    ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 152, 160), (0, 200, 208)]
    (by decide +kernel) rfl (fun _ h ↦ .tail _ (.tail _ (.tail _ h))) (os := [56, 64, 104]) rfl (by decide +kernel)
    ⟨fun s1 h1 ↦ ?_, fun s1 h1 ↦ ?_, fun s1 h1 ↦ ?_, trivial⟩
  · -- No list has `2^64 - 1` words.
    have hcap : cap = 18446744073709551615#64 := e72.symm.trans (of_decide_eq_true (eq64.symm.trans h1.hc.1))
    have hbl : wordsBlk q cap.toNat = [(q, 8 * cap.toNat)] := ite_eq_right (by rw [hcap]; decide)
    have hcl := hH.cr.blk_lt (p := q) (n := 8 * cap.toNat) (mem_besides (by
      rw [hbl]
      exact List.mem_cons_self))
    rw [hcap] at hcl
    exact absurd hcl (by decide)
  · exact .done _ (to_end (P := ⟨sp, sc, cnt, cap, q, 0⟩) ⟨σ, ctrl, t, hH.leaf he h1 8 rfl⟩ hcnt
      ((h1.hm.regs .rbx (.load 0 80 8) rfl).trans e80) ((h1.hm.regs .r13 (.load 0 72 8) rfl).trans e72) h1.pc)
  · obtain ⟨n, hn⟩ : ∃ n, (reg st.data .rsi).toNat = n := ⟨_, rfl⟩
    have h0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ ne64 h1.hc.1 (BitVec.eq_of_toNat_eq (hn.trans h0))
    have hs1 := ((hH.leaf he h1 8 rfl).add (leaf_word h1 (o := 200) (.load 0 72 8) (by decide +kernel) e72
      (by decide))).add (leaf_word h1 (o := 152) (.load 0 80 8) (by decide +kernel) e80 (by decide))
    refine cpus_run (P := ⟨sp, sc, cnt, cap, q, n⟩) (i := 0) hp hc he hS hcnt h0 (hn ▸ hle) ⟨⟨σ, ctrl, t, hs1⟩,
      ⟨((h1.hm.regs .r14 (.load 0 80 8) rfl).trans e80).trans (BitVec.add_zero _).symm, ?_, h1.hm.regs .rbp _ rfl,
        (h1.hm.regs .r13 (.load 0 72 8) rfl).trans e72, (h1.hm.regs .rbx (.load 0 80 8) rfl).trans e80⟩⟩ h1.pc
    refine (h1.hm.regs .r12 (.bin .add .W64 (.load 0 80 8) (.bin .mul .W64 (.reg .rsi) (.lit 8)))
      (by decide +kernel)).trans ?_
    rw [add64, e80]
    refine congrArg (q + ·) ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    show (reg st.data .rsi * BitVec.ofNat 64 8).toNat = (BitVec.ofNat 64 (8 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hn]
    omega

#guard_axioms siblings_run

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
