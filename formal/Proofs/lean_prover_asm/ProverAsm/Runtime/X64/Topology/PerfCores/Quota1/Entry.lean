module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota1.Find
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota1.Parents
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v1` in `perf_cores`: the three places (x86-64)

`quota1_run`: from directive `1422` to the segment's end. The path and the text get their first blocks; then a table's
three functions give a mount point each (`const_res`, `find_res`), until one gives a directory that exists.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.Mount
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt PopSpec popLabel)
open ProverAsm.Runtime.Topo.PathFwd (StartsWithSpec startsWithLabel)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The five words that a mount point's function returns, and the path and the text. -/
abbrev resW (u : JU) (v : JV) (C P E D Q N : BitVec 64) : List (Nat × BitVec 64) :=
  (328, v.cr) :: (336, v.M) :: (344, v.K) :: (352, v.rp) :: (360, v.rl) :: pW C P E D Q N u.ws

/-- **What a mount point's function returns**, the place `i`: none, or a mount point. -/
def MountRes [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (u : JU)
    (i : Nat) (C P E D Q N : BitVec 64) (m : MachineData) : Prop :=
  (WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 8 (2 ^ 64 - 2) ∧
      PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N m) ∨
    ∃ v : JV, v.i = i ∧ Mnt m v ∧ v.cr.toNat ≠ 2 ^ 64 - 2 ∧
      (∃ o : Nat, v.rp = u.ag + BitVec.ofNat 64 o ∧ o + v.rl.toNat ≤ u.cg.toNat) ∧
        ∃ σ, Cr rt S σ0 tb R m0 8 σ (pL C P D Q (v.B u)) (resW u v C P E D Q N) m

/-- **The head of the loop** over the places, at `1447`, for the place `i`. -/
def Head [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (u : JU)
    (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1447) ∧ reg st.data .r15 = BitVec.ofNat 64 (8 * i) ∧ reg st.data .rdx = u.len ∧
    ∃ C P E D Q N, PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data ∧ reg st.data .rbp = P

end

set_option Elab.async false

sym_walk w1422 := run code jumpTargets [] 1422 (slotS "malloc")
sym_walk w1425 := run code jumpTargets [2746] 1425 (slotS "malloc")
sym_walk w1433 := run code jumpTargets [1447, 2756] 1433 frameS
sym_walk w1442 := run code jumpTargets [1447, 1590] 1442 frameS
sym_walk w1447a := run code jumpTargets [] 1447 (wst [840, 24] [1] [(.rsp, .ptr 0 8), (.r15, .lit 0)]
  [(topoMountTable, 1)] [⟨1, 0, 8, .label (topoMountFns.getD 0 "")⟩])
sym_walk w1447b := run code jumpTargets [] 1447 (wst [840, 24] [1] [(.rsp, .ptr 0 8), (.r15, .lit 8)]
  [(topoMountTable, 1)] [⟨1, 8, 8, .label (topoMountFns.getD 1 "")⟩])
sym_walk w1447c := run code jumpTargets [] 1447 (wst [840, 24] [1] [(.rsp, .ptr 0 8), (.r15, .lit 16)]
  [(topoMountTable, 1)] [⟨1, 16, 8, .label (topoMountFns.getD 2 "")⟩])
sym_walk w1452 := run code jumpTargets [1442, 1455] 1452 frameS
sym_walk w1455 := run code jumpTargets [1468, 1477, 1498, 1570] 1455 frameS
sym_walk w1590 := run code jumpTargets [1651] 1590 frameS
sym_walk w2746 := run code jumpTargets [] 2746 frameS
sym_walk w2756 := run code jumpTargets [] 2756 frameS

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {u : JU} {i : Nat} {C P E D Q N : BitVec 64} {st : MachineState}

omit [Host] in
/-- The words of a result in the frame, added to those kept. -/
theorem Cr.addRes [Kraken.Labels] {L : List Blk} {v : JV} {m : MachineData}
    (h : Cr rt S σ0 tb R m0 8 σ L (pW C P E D Q N u.ws) m)
    (h1 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 8 v.cr.toNat)
    (h2 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 v.M.toNat)
    (h3 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 344) 8 v.K.toNat)
    (h4 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 352) 8 v.rp.toNat)
    (h5 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 360) 8 v.rl.toNat) :
    Cr rt S σ0 tb R m0 8 σ L (resW u v C P E D Q N) m := ((((h.addW h5).addW h4).addW h3).addW h2).addW h1

/-- **A constant mount point.** -/
theorem const_res {f s : Label} {n : Nat} (hs : MountConstSpec f s n rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (hl : s ∈ topoMountLabels) (hr : ((Kraken.label! s).toBitVec, n) ∈ topoImageReads)
    (h1 : 1 < n) (hn : n < 2 ^ 64) (h : PV rt S σ0 tb R m0 u.B u.ws 0 C P E D Q N st.data)
    (hpc : st.pc = Kraken.label! f ∧ retOf st.data = Host.addrOf (k + 1452))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hsi : reg st.data .rsi = u.ag)
    (hdx : reg st.data .rdx = u.len) :
    Eventually (step1 Host.exe) (fun st' ↦ Ret k 1452 st st' ∧ MountRes rt S σ0 tb R m0 u i C P E D Q N st'.data)
        st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  refine (Spec.apply (hs σ) hpc.1 ⟨hC.callOk he hS (tk := []) (.refl _),
    by rw [hdi]; exact hC.outOk he hS (by decide) (by decide)⟩).mono
      fun st1 ⟨g1, g2, e, _, w1, w2, w3, w4, w5⟩ ↦ ?_
  rw [hdi] at e w1 w2 w3 w4 w5
  rw [addr_add] at w2 w3 w4 w5
  rw [hsi] at w4
  rw [hdx] at w5
  obtain ⟨hC1, -⟩ := hC.callF he hS e g2 (.refl _) [(328, 40)] (fun _ hp ↦ .inl ⟨_, List.mem_singleton_self _, hp⟩)
    (fun _ h ↦ h) (pcOk_in (in24 hwk) (by decide +kernel))
  have hK : (BitVec.ofNat 64 n).toNat = n := nlit hn
  let v : JV := ⟨(Kraken.label! s).toBitVec, BitVec.ofNat 64 n, 18446744073709551615#64, u.ag, u.len, 0, i⟩
  refine ⟨⟨g1.trans hpc.2, e.post.1.1⟩, .inr ⟨v, rfl, ⟨.inr ⟨rfl, rfl⟩, .inr ⟨n, hr, Nat.le_of_eq hK⟩, 1, ?_, ?_⟩,
    (show (18446744073709551615#64).toNat ≠ 2 ^ 64 - 2 by decide), ⟨0, (BitVec.add_zero _).symm,
    by rw [Nat.zero_add]; exact hu⟩, σ,
    hC1.addRes (v := v) w1 w2 (by rw [show v.K.toNat = n from hK]; exact w3) w4 w5⟩⟩
  · rw [show v.K.toNat = n from hK]
    exact h1
  · have h2 : bt st1.data.dmem ((Kraken.label! s).toBitVec + BitVec.ofNat 64 1) = 115 := by
      unfold bt
      rw [he.img_get hC1.body hr (i := 1) h1]
      exact congrArg (fun x : Option UInt8 ↦ (x.getD 0).toNat) (he.img.2.2.2.2.2.2.2.1 s hl)
    show bt st1.data.dmem ((Kraken.label! s).toBitVec + BitVec.ofNat 64 1) ≠ 47 ∧ _
    rw [h2]
    exact ⟨by decide, by decide⟩

/-- **`find_mountpoint`'s answer.** -/
theorem find_res (hs : FindMountSpec rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hu : u.len.toNat ≤ u.cg.toNat) (h : PV rt S σ0 tb R m0 u.B u.ws 0 C P E D Q N st.data)
    (hpc : st.pc = Kraken.label! findMountLabel ∧ retOf st.data = Host.addrOf (k + 1452))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hsi : reg st.data .rsi = u.ag)
    (hdx : reg st.data .rdx = u.len) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k 1452 st st' ∧ MountRes rt S σ0 tb R m0 u i C P E D Q N st'.data) ∨
      TopoStop st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hcg := (hC.bufC (p := u.ag) (cap := u.cg.toNat) (o := 0) (n := u.len.toNat) he hS (fun _ h ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) (by omega)).1
  rw [BitVec.add_zero] at hcg
  refine (stop_apply (hs σ) hpc.1 ⟨hC.io he hS (tk := []) (.refl _),
    by rw [hdi]; exact hC.outN he hS (by decide) (by decide), by rw [hsi, hdx]; exact hcg⟩).mono
      fun st1 h1 ↦ h1.imp (fun ⟨g1, g2, σ', h1⟩ ↦ ?_) id
  have hG : ∀ p, FindMountG st.data p → Pc m0 [(328, 40)] p := fun p hp ↦ by
    rw [FindMountG, hdi] at hp
    exact hp.imp (fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩) .inl
  rcases h1 with ⟨e, w1⟩ | ⟨q, n, a, b, e, hn, ⟨w1, w2, w3, _⟩, ho, hab, hb, w4, w5⟩
  · obtain ⟨hC1, -⟩ := hC.callF he hS e g2 (.refl _) [(328, 40)] hG (fun _ h ↦ h) (pcOk_in (in24 hwk)
      (by decide +kernel))
    rw [hdi] at w1
    exact ⟨⟨g1.trans hpc.2, e.post.1.1⟩, .inl ⟨w1, ⟨σ', hC1⟩, hle, hle2, hwk⟩⟩
  · obtain ⟨hC1, -⟩ := hC.callF he hS e g2 (.refl _) [(328, 40)] hG (fun _ h ↦ h) (pcOk_in (in24 hwk)
      (by decide +kernel))
    rw [hdi] at w1 w2 w3 w4 w5
    rw [addr_add] at w2 w3 w4 w5
    rw [hsi] at w4
    rw [hdx] at hb
    obtain ⟨x, hx⟩ := word_reg w1
    obtain ⟨y, hy⟩ := word_reg w5
    let v : JV := ⟨q, x, x, u.ag + BitVec.ofNat 64 a, y, n, i⟩
    refine ⟨⟨g1.trans hpc.2, e.post.1.1⟩, .inr ⟨v, rfl, ⟨.inl ⟨hx, hC1.buf_lt fun _ h ↦ List.mem_append_left _ h⟩,
      .inl (Nat.le_of_eq hx), by rw [show v.K.toNat = n from hx]; exact ho⟩, ?_, ⟨a, rfl, ?_⟩, σ', ?_⟩⟩
    · rw [show v.cr.toNat = n from hx]
      omega
    · rw [show v.rl.toNat = b - a from hy]
      omega
    · exact (hC1.reorder (mnt_perm (v := v)).symm).addRes (v := v) (by rw [show v.cr.toNat = n from hx]; exact w1) w2
        (by rw [show v.K.toNat = n from hx]; exact w3) w4 (by rw [show v.rl.toNat = b - a from hy]; exact w5)

/-- **After a mount point's function.** -/
theorem e1452_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : MountRes rt S σ0 tb R m0 u i C P E D Q N st.data) (h15 : reg st.data .r15 = BitVec.ofNat 64 (8 * i))
    (hb : reg st.data .rbp = P) (hle2 : N.toNat ≤ D.toNat) (hpc : st.pc = Host.addrOf (k + 1452))
        : Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u i) st := by
  rcases h with ⟨hw, h⟩ | ⟨v, rfl, hm, hcr, hrest, σ, hC⟩
  · have e1 : ∀ ret, (Sym.load 0 328 8).eval (cenv m0 [] [] st.data ret) = BitVec.ofNat 64 (2 ^ 64 - 2) := fun _ ↦
      load_word rfl hw
    refine h.go0 hp w1452 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
    · exact .done _ (.inr (.inl ⟨h1.pc, (h1.hm.regs .r15 _ rfl).trans h15, C, P, E, D, Q, N, h1.pv rfl 8 rfl,
        (h1.hm.regs .rbp _ rfl).trans hb⟩))
    · exact absurd ((e1 _).trans (show BitVec.ofNat 64 (2 ^ 64 - 2) = BitVec.ofNat 64 18446744073709551614 by decide))
        (of_decide_eq_false (eq64.symm.trans h1.hc.1))
  have hkin : ∀ q ∈ resW u v C P E D Q N, q.1 ∈ [328, 336, 344, 352, 360] ++ ([24, 32, 40] ++ ([72, 80, 88] ++ wk)) :=
      fun q hq ↦ by
    simp only [resW, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | hq
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact List.mem_append_right _ (in24 u.wk q hq)
  have ld : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ resW u v C P E D Q N → ∀ ret,
      (Sym.load 0 o 8).eval (cenv m0 [] [] st.data ret) = x := fun hx _ ↦ hC.fr.load (List.mem_append_left _ hx)
  refine Cr.step0 (j := 0) (ex' := resW u v C P E D Q N) hp w1452 he (by omega) hC hpc (by decide +kernel)
    ⟨hC.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in hkin (by decide +kernel))
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · refine absurd ?_ hcr
    rw [← ld (o := 328) (x := v.cr) (by simp), of_decide_eq_true (eq64.symm.trans h1.hc.1)]
    exact (show (BitVec.ofNat 64 18446744073709551614).toNat = 2 ^ 64 - 2 by decide)
  have hC1 := h1.cr 8 rfl
  have eax : reg st1.data .rax = v.cr := (h1.hm.regs .rax _ rfl).trans (ld (by simp) _)
  have ld1 : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ resW u v C P E D Q N → ∀ ret,
      (Sym.load 0 o 8).eval (cenv m0 [] [] st1.data ret) = x := fun hx _ ↦ hC1.fr.load (List.mem_append_left _ hx)
  have hK : v.K ≠ 0 := fun h0 ↦ by
    have := hm.pos
    rw [h0] at this
    exact absurd this (Nat.lt_irrefl _)
  -- The words kept: all but the path's length.
  have hsub : ∀ q ∈ (24, C) :: (32, P) :: (vecW 72 D Q N ++ u.ws), q ∈ resW u v C P E D Q N := fun q hq ↦ by
    simp only [resW, pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have hkin2 : ∀ q ∈ (24, C) :: (32, P) :: (vecW 72 D Q N ++ u.ws), q.1 ∈ [24, 32, 72, 80, 88, 16, 48, 104, 112, 120] :=
      fun q hq ↦ by
    simp only [vecW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine Cr.step0 (j := 0) (ex' := (24, C) :: (32, P) :: (vecW 72 D Q N ++ u.ws)) hp w1455 he (by omega) hC1 h1.pc
    (by decide +kernel) ⟨hC1.fr.rsp, trivial⟩ trivial [(0, 40, 48), (0, 56, 72)] (by decide +kernel) rfl hsub
    (missOk_in hkin2 (by decide +kernel)) ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, trivial⟩
  · exact absurd ((ld1 (o := 344) (x := v.K) (by simp) _).symm.trans (zero64 h2.hc.2.1)) hK
  · exact absurd ((ld1 (o := 344) (x := v.K) (by simp) _).symm.trans (zero64 h2.hc.2.1)) hK
  all_goals
    have hC2 := h2.cr 8 rfl
    have hJ : JB rt S σ0 tb R m0 u v 8 C P 0#64 D Q N st2.data := by
      have hC3 := ((hC2.addW (x := 0#64) (h2.word (o := 40) (v := .lit 0) (by decide) (by decide +kernel) rfl)).addW
        (x := v.rp) (h2.word (o := 56) (v := .load 0 352 8) (by decide) (by decide +kernel) (ld1 (by simp) _))).addW
        (x := v.M) (h2.word (o := 64) (v := .load 0 336 8) (by decide) (by decide +kernel) (ld1 (by simp) _))
      refine ⟨⟨⟨⟨σ, hC3.withFr (hC3.fr.sub fun q hq ↦ ?_)⟩, Nat.zero_le _, hle2, v.wk u⟩, ?_,
        (h2.hm.regs .r12 _ rfl).trans (ld1 (by simp) _), (h2.hm.regs .r14 _ rfl).trans eax, hrest⟩,
        (h2.hm.regs .rbx _ rfl).trans (ld1 (by simp) _),
        (h2.hm.regs .r15 _ rfl).trans ((h1.hm.regs .r15 _ rfl).trans h15)⟩
      · simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
        rcases hq with h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
      · refine hm.move he hC hC2 (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
          h))) fun q ⟨b, h3, h4⟩ ↦ ?_
        have h5 : InBlks (pL C P D Q (v.B u)) q :=
          ⟨b, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h3)), h4⟩
        exact (h2.keepsL he hC1 h5).trans (h1.keepsL he hC h5)
  · have h3 := gt64 h2.hc.1
    rw [ld1 (o := 24) (x := C) (by simp), ld1 (o := 344) (x := v.K) (by simp)] at h3
    exact e1570_run hp hfr hex hcp hre he hS hJ h3 h2.pc
  · have h3 := le_max h2.hc.1
    rw [ld1 (o := 24) (x := C) (by simp), ld1 (o := 344) (x := v.K) (by simp)] at h3
    exact e1468_run hp hfr hex hcp hre he hS hJ (h2.hm.regs .r13 _ rfl) ((h2.hm.regs .rbp _ rfl).trans
      ((h1.hm.regs .rbp _ rfl).trans hb)) h3 h2.pc

/-- The table's word for the place `i`. -/
theorem table_known (he : Ent rt S σ0 tb m0) {m : MachineData} {L : List Blk} (hB : Body rt σ0 [] (WrC S tb m0)
    R m0 σ L m)
    (hi : i < 3) : ∀ b < 8, m.dmem.get? ((Kraken.label! topoMountTable).toBitVec + BitVec.ofNat 64 (8 * i + b)) =
      some (byteOf (Kraken.label! (topoMountFns.getD i "")).toBitVec b) := fun b hb ↦ by
  have hl : i < topoMountFns.length := hi
  have h1 := he.img.2.2.2.2.2.2.2.2.1 i hl
  rw [← List.getD_eq_getElem _ "" hl] at h1
  have h2 := (he.img_word hB (own_img (l := topoMountTable) (n := 24) (by simp [topoImageOwn])) (o := 8 * i) (n := 8)
    (by simp only; omega) h1).bytes b hb
  exact h2

/-- **One place**: its function is called, and the directory is looked for. -/
theorem quota1_head (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (hm0 : MountConstSpec mount0Label mount0Str 18 rt S')
    (hm1 : MountConstSpec mount1Label mount1Str 26 rt S') (hfm : FindMountSpec rt S' tb) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hu : u.len.toNat ≤ u.cg.toNat) (hi : i < 3) (h : Head rt S k σ0 tb R m0 u i st) :
    Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u i) st := by
  obtain ⟨hpc, h15, hdx, C, P, E, D, Q, N, h, hb⟩ := h
  obtain ⟨σ, hC⟩ := h.cr
  have ht := own_img (l := topoMountTable) (n := 24) (by simp [topoImageOwn])
  have hwin := he.img_win hC.body.kept ht (Nat.succ_pos 23)
  have next : ∀ {st1 st2 : MachineState}, reg st1.data .r15 = reg st.data .r15 → reg st1.data .rbp = reg st.data .rbp →
      Ret k 1452 st1 st2 → MountRes rt S σ0 tb R m0 u i C P E D Q N st2.data →
      Eventually (step1 Host.exe) (TryEnd rt S k σ0 tb R m0 u i) st2 := fun a1 a2 g1 g2 ↦
    e1452_run hp hfr hex hcp hre he hS g2 ((g1.2 .r15 rfl).trans (a1.trans h15)) ((g1.2 .rbp rfl).trans (a2.trans hb))
      h.le2 g1.1
  have known := table_known he hC.body hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine Cr.step (j := 1452) (ex' := pW C P E D Q N u.ws) hp w1447a he (by omega) hC [] [(_, 24)] hpc
      (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact hwin) .nil (fun _ h ↦ nomatch h)
      ⟨hC.fr.rsp, h15, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact known)
      trivial trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in (in24 u.wk) (by decide +kernel))
      (fun _ h ↦ nomatch h) ⟨fun st1 h1 ↦ ?_, trivial⟩
    exact Eventually.bind (const_res hm0 he hS hu (by simp [topoMountLabels, mount0Str])
      (topoReads_lab (by simp [topoImageCallees, mount0Str])) (by decide) (by decide)
      ⟨⟨σ, h1.cr 0 rfl⟩, h.le, h.le2, h.wk⟩ h1.pc (h1.hm.regs .rdi _ rfl)
      ((h1.hm.regs .rsi _ rfl).trans (hC.fr.load (List.mem_append_left _ (by simp)))) ((h1.hm.regs .rdx _ rfl).trans
      hdx))
      fun st2 ⟨g1, g2⟩ ↦ next (h1.hm.regs .r15 _ rfl |>.trans h15.symm) (h1.hm.regs .rbp _ rfl) g1 g2
  · refine Cr.step (j := 1452) (ex' := pW C P E D Q N u.ws) hp w1447b he (by omega) hC [] [(_, 24)] hpc
      (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact hwin) .nil (fun _ h ↦ nomatch h)
      ⟨hC.fr.rsp, h15, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact known)
      trivial trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in (in24 u.wk) (by decide +kernel))
      (fun _ h ↦ nomatch h) ⟨fun st1 h1 ↦ ?_, trivial⟩
    exact Eventually.bind (const_res hm1 he hS hu (by simp [topoMountLabels, mount1Str])
      (topoReads_lab (by simp [topoImageCallees, mount1Str])) (by decide) (by decide)
      ⟨⟨σ, h1.cr 0 rfl⟩, h.le, h.le2, h.wk⟩ h1.pc (h1.hm.regs .rdi _ rfl)
      ((h1.hm.regs .rsi _ rfl).trans (hC.fr.load (List.mem_append_left _ (by simp)))) ((h1.hm.regs .rdx _ rfl).trans
      hdx))
      fun st2 ⟨g1, g2⟩ ↦ next (h1.hm.regs .r15 _ rfl |>.trans h15.symm) (h1.hm.regs .rbp _ rfl) g1 g2
  · refine Cr.step (j := 1452) (ex' := pW C P E D Q N u.ws) hp w1447c he (by omega) hC [] [(_, 24)] hpc
      (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
        rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact hwin) .nil (fun _ h ↦ nomatch h)
      ⟨hC.fr.rsp, h15, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact known)
      trivial trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in (in24 u.wk) (by decide +kernel))
      (fun _ h ↦ nomatch h) ⟨fun st1 h1 ↦ ?_, trivial⟩
    exact Eventually.bind (find_res hfm he hS hu ⟨⟨σ, h1.cr 0 rfl⟩, h.le, h.le2, h.wk⟩ h1.pc (h1.hm.regs .rdi _ rfl)
      ((h1.hm.regs .rsi _ rfl).trans (hC.fr.load (List.mem_append_left _ (by simp)))) ((h1.hm.regs .rdx _ rfl).trans
      hdx))
      fun st2 h2 ↦ h2.elim (fun ⟨g1, g2⟩ ↦ next (h1.hm.regs .r15 _ rfl |>.trans h15.symm) (h1.hm.regs .rbp _ rfl) g1 g2)
        fun h2 ↦ .done _ (.inr (.inr h2))

/-- **The three places**, from the place `i`: to a directory that exists, to `1651` with none, or to a stop. -/
theorem places_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb) (hcp : MemcpySpec rt S')
    (hre : ReserveStdSpec rt S') (hm0 : MountConstSpec mount0Label mount0Str 18 rt S')
    (hm1 : MountConstSpec mount1Label mount1Str 26 rt S') (hfm : FindMountSpec rt S' tb) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hu : u.len.toNat ≤ u.cg.toNat) : ∀ n i, i + (n + 1) = 3 → ∀ st, Head rt S k σ0 tb R m0 u i st →
      Eventually (step1 Host.exe) (fun st' ↦ MountFound rt S k σ0 tb R m0 u st' ∨ (st'.pc = Host.addrOf (k + 1651) ∧
        ∃ C P E D Q N, PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st'.data ∧ reg st'.data .rbp = P) ∨ TopoStop st') st
  | n, i, hi, st, h => by
    refine Eventually.bind (quota1_head hp hfr hex hcp hre hm0 hm1 hfm he hS hu (by omega) h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hpc, h15, C, P, E, D, Q, N, h1, hb⟩ | h1
    · exact .done _ (.inl h1)
    · have e : ∀ ret, (Sym.bin .add .W64 (.lit 8) (.reg .r15)).eval (cenv m0 [] [] st1.data ret) =
          BitVec.ofNat 64 (8 * (i + 1)) := fun ret ↦ by
        rw [add64, cenv_reg, h15]
        show BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) = _
        rw [← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]
      refine h1.go0 hp w1442 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
        ⟨fun st2 h2 ↦ ?_, fun st2 h2 ↦ ?_, trivial⟩
      · refine (h2.pv rfl 8 rfl).go0 hp w1590 he (by omega) h2.pc 0 (by decide +kernel) [] (by decide +kernel) rfl
          (by decide +kernel) ⟨fun st3 h3 ↦ .done _ (.inr (.inl ⟨h3.pc, C, P, E, D, Q, N, h3.pv rfl 8 rfl,
            (h3.hm.regs .rbp _ rfl).trans ((h2.hm.regs .rbp _ rfl).trans hb)⟩)), trivial⟩
      · match n, hi with
        | 0, hi =>
          obtain rfl : i = 2 := by omega
          exact absurd (e _) (of_decide_eq_false (eq64.symm.trans h2.hc.1))
        | n + 1, hi =>
          exact places_run hp hfr hex hcp hre hm0 hm1 hfm he hS hu n (i + 1) (by omega) st2 ⟨h2.pc,
            (h2.hm.regs .r15 _ rfl).trans (e _), (h2.hm.regs .rdx _ rfl).trans (h1.ld (by simp)), C, P, E, D, Q, N,
            h2.pv rfl 8 rfl, (h2.hm.regs .rbp _ rfl).trans hb⟩
    · exact .done _ (.inr (.inr h1))

/-- **`quota_v1`**, from directive `1422`. -/
theorem quota1_run (hp : NativeRustcX64.Placed code k) (hma : MallocSpec rt S') (hfr : FreeSpec rt S') (hex : FsExistsSpec rt S' tb)
    (hcp : MemcpySpec rt S') (hre : ReserveStdSpec rt S') (hm0 : MountConstSpec mount0Label mount0Str 18 rt S')
    (hm1 : MountConstSpec mount1Label mount1Str 26 rt S') (hfm : FindMountSpec rt S' tb) (hpo : PopSpec rt S')
    (hst : StartsWithSpec rt S') (hqr : QuotaReadSpec rt S' tb)
    (hn1 : BytesAt m0.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.480").toBitVec quotaName)
    (hn2 : BytesAt m0.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.481").toBitVec periodName)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hu : u.len.toNat ≤ u.cg.toNat)
    (hC : Cr rt S σ0 tb R m0 8 σ u.B u.ws st.data) (hpc : st.pc = Host.addrOf (k + 1422)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  refine Cr.slot (j := 1425) (ex' := u.ws) hp w1422 he hS1 hC (.inl (by simp [runtimeSyms])) hpc (by decide +kernel)
    [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (missOk_in u.wk (by decide +kernel)) ⟨fun st1 h1 ↦ ?_, trivial⟩
  refine Eventually.bind ((h1.cr 0 rfl).malloc hma he hS h1.pc (n := 128) (congrArg BitVec.toNat (h1.hm.regs .rdi _
    rfl)) (by decide) (pcOk_in u.wk (by decide +kernel))) fun st2 ⟨g1, _, σ2, g2⟩ ↦ ?_
  have ms : missOk (kept u.ws) [(0, 0, 8), (0, 24, 48)] = true := missOk_in u.wk (by decide +kernel)
  rcases g2 with ⟨h0, hC2⟩ | ⟨h0, hC2⟩
  · refine Cr.slot (j := 1433) (ex' := u.ws) hp w1425 he hS1 hC2 (.inl (by simp [runtimeSyms])) g1 (by decide +kernel)
      [(0, 0, 8), (0, 24, 48)] (by decide +kernel) rfl (fun _ h ↦ h) ms ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    · exact (stop_run .quota1Path rfl (fun _ h ↦ h) hp w2746 he hS1 (h3.cr 8 rfl) h3.pc rfl (by decide +kernel)).mono
        fun _ h ↦ .inr h
    · exact absurd h0 (ne64 h3.hc.1)
  refine Cr.slot (j := 1433) (ex' := u.ws) hp w1425 he hS1 hC2 (.inl (by simp [runtimeSyms])) g1 (by decide +kernel)
    [(0, 0, 8), (0, 24, 48)] (by decide +kernel) rfl (fun _ h ↦ h) ms ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · exact absurd (zero64 h3.hc.1) h0
  have hC3 := ((h3.cr 0 rfl).addW (h3.word (o := 40) (v := .lit 0) (x := 0#64) (by decide) (by decide +kernel)
    rfl)).addW (h3.word (o := 32) (v := .reg .rax) (x := reg st2.data .rax) (by decide) (by decide +kernel) rfl)
  have hC3 := hC3.addW (h3.word (o := 24) (v := .lit 128) (x := 128#64) (by decide) (by decide +kernel) rfl)
  have hin : ∀ q ∈ vecW 24 128#64 (reg st2.data .rax) 0#64 ++ u.ws, q.1 ∈ [24, 32, 40] ++ wk := fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    refine hq.imp (fun hq ↦ ?_) (u.wk q)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  refine Eventually.bind (hC3.malloc hma he hS h3.pc (n := 20) (congrArg BitVec.toNat (h3.hm.regs .rdi _ rfl))
    (by decide) (pcOk_in hin (by decide +kernel))) fun st4 ⟨d1, d2, σ4, d3⟩ ↦ ?_
  have ms4 : missOk (kept (vecW 24 128#64 (reg st2.data .rax) 0#64 ++ u.ws)) [(0, 72, 96)] = true :=
    missOk_in hin (by decide +kernel)
  rcases d3 with ⟨e0, hC4⟩ | ⟨e0, hC4⟩
  · refine Cr.step0 (j := 0) (ex' := _) hp w1433 he hS1 hC4 d1 (by decide +kernel) ⟨hC4.fr.rsp, trivial⟩ trivial
      [(0, 72, 96)] (by decide +kernel) rfl (fun _ h ↦ h) ms4 ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
    · exact (stop_run .quota1Mount rfl (fun _ h ↦ h) hp w2756 he hS1 (h5.cr 8 rfl) h5.pc rfl (by decide +kernel)).mono
        fun _ h ↦ .inr h
    · exact absurd e0 (ne64 h5.hc.1)
  refine Cr.step0 (j := 0) (ex' := vecW 24 128#64 (reg st2.data .rax) 0#64 ++ u.ws) hp w1433 he hS1 hC4 d1
    (by decide +kernel) ⟨hC4.fr.rsp, trivial⟩ trivial
    [(0, 72, 96)] (by decide +kernel) rfl (fun _ h ↦ h) ms4 ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
  · exact absurd (zero64 h5.hc.1) e0
  have hC5 := ((h5.cr 8 rfl).addW (h5.word (o := 88) (v := .lit 0) (x := 0#64) (by decide) (by decide +kernel)
    rfl)).addW (h5.word (o := 80) (v := .reg .rax) (x := reg st4.data .rax) (by decide) (by decide +kernel) rfl)
  have hC5 := hC5.addW (h5.word (o := 72) (v := .lit 20) (x := 20#64) (by decide) (by decide +kernel) rfl)
  have hv : PV rt S σ0 tb R m0 u.B u.ws 8 128#64 (reg st2.data .rax) 0#64 20#64 (reg st4.data .rax) 0#64 st5.data := by
    refine ⟨⟨σ4, (hC5.withFr (hC5.fr.sub fun q hq ↦ ?_)).reorder (List.Perm.swap _ _ _)⟩, by decide, by decide, u.wk⟩
    simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  refine Eventually.bind (places_run hp hfr hex hcp hre hm0 hm1 hfm he hS hu 2 0 rfl st5 ⟨h5.pc, h5.hm.regs .r15 _ rfl,
    (h5.hm.regs .rdx _ rfl).trans (hC4.fr.load (List.mem_append_left _ (by simp))), _, _, _, _, _, _, hv,
    (h5.hm.regs .rbp _ rfl).trans ((d2 .rbp rfl).trans (h3.hm.regs .rbp _ rfl))⟩) fun st6 h6 ↦ ?_
  rcases h6 with h6 | ⟨f1, C, P, E, D, Q, N, f2, f3⟩ | h6
  · exact parents_run hp hfr hpo hst hqr hn1 hn2 he hS h6
  · exact free_run hp hfr he hS f2 f3 f1
  · exact .done _ (.inr h6)

end

end

end ProverAsm.Runtime.Topo.PerfCores
