module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota.Deps
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.File
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.Parse
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v2` in `perf_cores`: the parents

`parents2_run`: from directive `1718`, while the path starts with `/sys/fs/cgroup`, its `cpu.max` is read and its last
two names are dropped: `cpu.max`, and the last name of the path before. The loop ends as the one of
`Quota1/Parents.lean`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt PopSpec popLabel)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **The loop's head**, at `1718`: `μ` is twice the path's length, and one more if the path may have a byte other than
`/` and `.`. -/
def AtHead2 [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (l : JL)
    (μ : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1718) ∧ ∃ C P E D Q N, PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data ∧
    (μ = 2 * E.toNat + 1 ∨ (μ = 2 * E.toNat ∧ ¬ PathOrd st.data.dmem P E.toNat))

/-- What one parent reaches: the segment's end, or the head with less than `2 * n + 1`. -/
def Next2 [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (l : JL)
    (n : Nat) (st : MachineState) : Prop :=
  QuotaEnd rt S k σ0 tb R m0 st ∨ ∃ μ < 2 * n + 1, AtHead2 rt S k σ0 tb R m0 l μ st

end

set_option Elab.async false

sym_walk w1718 := run code jumpTargets [] 1718 frameS
sym_walk w1726 := run code jumpTargets [1730, 1740, 2351] 1726 frameS
sym_walk w1730 := run code jumpTargets [1735, 1743, 2296] 1730 (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .rbx)) (.lit 18446744073709551615), 1, 0)])
sym_walk w1735 := run code jumpTargets [1743] 1735
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r15) (.reg .rbx), 1, 0)])
sym_walk w1743 := run code jumpTargets [1747, 2192] 1743 frameS
sym_walk w1747 := run code jumpTargets [1759] 1747
  (wst [840, 7] [] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r15) (.reg .rbx), 1, 0)])
sym_walk w1866 := run code jumpTargets [] 1866 frameS
sym_walk w1869 := run code jumpTargets [] 1869 frameS
sym_walk w1871 := run code jumpTargets [1718] 1871 frameS
sym_walk w2192 := run code jumpTargets [] 2192 frameS
sym_walk w2199 := run code jumpTargets [1747] 2199 frameS
sym_walk w2296 := run code jumpTargets [] 2296 frameS
sym_walk w2303 := run code jumpTargets [1735] 2303 frameS
sym_walk w2351 := run code jumpTargets [2356] 2351 (slotS "free")
sym_walk w2356 := run code jumpTargets [2362] 2356 (slotS "free")

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {l : JL}
  {C P E D Q N : BitVec 64} {e n : Nat} {st : MachineState}

/-- **The end**: the text and the path are freed. -/
theorem e2351_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data) (hpc : st.pc = Host.addrOf (k + 2351)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  obtain ⟨σ, hC⟩ := h.cr
  have hin : ∀ q ∈ vecW 24 C P E ++ l.ws, q.1 ∈ [24, 32, 40] ++ wk := fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    refine hq.imp (fun hq ↦ ?_) (l.wk q)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hend : ∀ q ∈ endW l.cb l.pb l.cg l.ag, q.1 ∈ wk := fun q hq ↦
    l.wk q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  refine Eventually.bind (Cr.freeIf (L' := bufBlk P C.toNat ++ l.B) (ex' := vecW 24 C P E ++ l.ws)
    hp w2351 hd.free he hS hC hpc (List.perm_append_comm_assoc _ _ _) (fun _ ↦ cap_zero (h.ld (x := D) (by simp)))
    (fun _ ↦ h.ld (x := Q) (by simp)) rfl rfl rfl [] (by decide) (by decide +kernel) (fun q hq ↦ ?_)
    (missOk_in hin (by decide +kernel)) (keptOk_in hin (by decide +kernel))) fun st1 ⟨g1, ⟨σ1, hC1⟩, _, _⟩ ↦ ?_
  · rw [List.mem_append] at hq
    exact hq.elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  refine Eventually.bind (Cr.freeIf (L' := l.B) (ex' := endW l.cb l.pb l.cg l.ag) hp w2356 hd.free he hS hC1
    (g1.elim id id) (.refl _) (fun _ ↦ cap_zero (hC1.fr.load (x := C) (List.mem_append_left _ (by simp))))
    (fun _ ↦ hC1.fr.load (x := P) (List.mem_append_left _ (by simp))) rfl rfl rfl [] (by decide) (by decide +kernel)
    (fun q hq ↦ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
    (missOk_in hend (by decide +kernel)) (keptOk_in hend (by decide +kernel))) fun st2 ⟨g4, ⟨σ2, hC2⟩, _, _⟩ ↦ ?_
  exact close_run hp hd.free he hS hC2 (g4.elim id id)

/-- **The last two names are dropped.** -/
theorem e1866_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : FB rt S σ0 tb R m0 l l.ws 8 C P E D Q N e st.data) (hn : e ≤ n) (hpc : st.pc = Host.addrOf (k + 1866)) :
    Eventually (step1 Host.exe) (Next2 rt S k σ0 tb R m0 l n) st := by
  have hS1 : fsz ≤ S := by omega
  refine h.pv.go0 hp w1866 he hS1 hpc 1869 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hF := h.move (h1.pv rfl 0 rfl) h1.path
  refine Eventually.bind (hF.pv.pop hd.pop he hS h1.pc (h1.hm.rg .rdi _ rfl)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, _, E2, g3, _, _, g4⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  have hE2 : E2.toNat ≤ e := g4 e hF.cpu.1 (by have := h.len; omega) hF.cpu.2.1 fun i h3 h4 ↦
    hF.cpu.2.2 i h3 (by have := h.len; omega)
  refine g3.go0 hp w1869 he hS1 g1.1 1871 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st3 h3 ↦ ?_, trivial⟩
  have hv := h3.pv rfl 0 rfl
  refine Eventually.bind (hv.pop hd.pop he hS h3.pc (h3.hm.rg .rdi _ rfl)) fun st4 h4 ↦ ?_
  rcases h4 with ⟨f1, f2, E4, f3, f4, f5, _⟩ | h4
  swap
  · exact .done _ (.inl (.inr h4))
  refine f3.go0 hp w1871 he hS1 f1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st5 h5 ↦ .done _ (.inr ?_), trivial⟩
  by_cases h6 : E4.toNat < n
  · exact ⟨_, by omega, h5.pc, C, P, E4, D, Q, N, h5.pv rfl 8 rfl, .inl rfl⟩
  · refine ⟨2 * E4.toNat, by omega, h5.pc, C, P, E4, D, Q, N, h5.pv rfl 8 rfl, .inr ⟨rfl, fun h7 ↦ f5 (by omega) ?_⟩⟩
    obtain ⟨σ, hC⟩ := hv.cr
    have h8 : E4.toNat = E2.toNat := by omega
    have hle := hv.le
    rw [h5.ro rfl, h8] at h7
    exact (pathOrd_eq fun i hi ↦ f2.bytes hC mem_path i (by omega)).mp h7

/-- **`cpu.max` is appended** to the path, which ends in the `/` at `e`; the file is read and parsed. -/
theorem e1747_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hl : l.Ok m0) (h : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data) (hbx : reg st.data .rbx = E)
    (h15 : reg st.data .r15 = P) (hroom : E.toNat + 7 ≤ C.toNat) (hE : E.toNat = e + 1) (h1e : 1 ≤ e)
    (hsl : bt st.data.dmem (P + BitVec.ofNat 64 e) = 47) (hn : e ≤ n) (hpc : st.pc = Host.addrOf (k + 1747)) :
    Eventually (step1 Host.exe) (Next2 rt S k σ0 tb R m0 l n) st := by
  have hS1 : fsz ≤ S := by omega
  have hCl := C.isLt
  obtain ⟨σ, hC⟩ := h.cr
  have hb : (P, C.toNat) ∈ pL C P D Q l.B := mem_path _ (mem_buf (by omega))
  have hwin := hC.blkWin he hb (k := 7) (by decide) hroom E.isLt
  have hin : ∀ p, InRange (P + BitVec.ofNat 64 E.toNat) 7 p → InBlks (pL C P D Q l.B) p := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := inRange_off hp
    exact ⟨_, hb, by rw [addr_add]; exact Hrk.inRange_at (hC.blkRd hb).2 (show E.toNat + x < C.toNat by omega)⟩
  have hks : ∀ q ∈ (24, C) :: (32, P) :: (72, D) :: (80, Q) :: l.ws, q.1 ∈ [24, 32, 72, 80, 48, 56, 64, 104, 112,
      120] := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine Cr.wr1 (j := 0) (ex' := (24, C) :: (32, P) :: (72, D) :: (80, Q) :: l.ws) hp w1747 he hS1 hC hpc
    (by decide +kernel) hwin hin (alias0 (by rw [add64, cenv_reg, cenv_reg, h15, hbx, ofNat_self]))
    [(0, 40, 48), (0, 88, 96), (0, 280, 296), (0, 320, 328), (1, 0, 7)] (by decide +kernel) rfl (fun q hq ↦ ?_)
    (missOk_in hks (by decide +kernel)) ⟨fun st1 h1 ↦ ?_, trivial⟩
  · simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have ev : ∀ ret, (Sym.bin .add .W64 (.reg .rbx) (.lit 7)).eval (cenv m0 [(P + BitVec.ofNat 64 E.toNat, 7)] [] st.data
      ret) = E + BitVec.ofNat 64 7 := fun _ ↦ add64.trans (congrArg (· + BitVec.ofNat 64 7) hbx)
  have nE : (E + BitVec.ofNat 64 7).toNat = E.toNat + 7 := by
    rw [nadd (by rw [nlit (by decide)]; omega), nlit (by decide)]
  have hC1 := (((((h1.cr 8 rfl).addW (x := HashSet.fr fsz m0 + BitVec.ofNat 64 280) (h1.word (o := 320)
      (v := .ptr 0 280)
    (by decide) (by decide +kernel) rfl)).addW (x := 1#64) (h1.word (o := 288) (v := .lit 1) (by decide)
    (by decide +kernel) rfl)).addW (x := 1881195675648#64) (h1.word (o := 280) (v := .lit 1881195675648) (by decide)
    (by decide +kernel) rfl)).addW (x := 0#64) (h1.word (o := 88) (v := .lit 0) (by decide) (by decide +kernel)
    rfl)).addW
    (x := E + BitVec.ofNat 64 7) (h1.word (o := 40) (v := .bin .add .W64 (.reg .rbx) (.lit 7)) (by decide)
    (by decide +kernel) (ev _))
  have hv : PV rt S σ0 tb R m0 l.B (l.fs m0) 8 C P (E + BitVec.ofNat 64 7) D Q 0#64 st1.data := by
    refine ⟨⟨σ, hC1.withFr (hC1.fr.sub fun q hq ↦ ?_)⟩, by rw [nE]; exact hroom, Nat.zero_le _, l.fsk m0⟩
    simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have hrg := hwin.2.2.1
  -- The bytes written: "cpu.", over the first byte of ".max".
  have hby : ∀ i < 7, bt st1.data.dmem (P + BitVec.ofNat 64 (E.toNat + i)) ≠ 47 := fun i hi ↦ by
    have w1 : ∀ j < 4, findWrite 1 j w1747.S0.mem = some (.lit 779448419, j) := by decide +kernel
    have w2 : ∀ j < 3, findWrite 1 (4 + j) w1747.S0.mem = some (.lit 2019650862, 1 + j) := by decide +kernel
    have h4 : st1.data.dmem.get? (P + BitVec.ofNat 64 E.toNat + BitVec.ofNat 64 i) = memByte _ w1747.S0.mem 1 _ i :=
      h1.hm.mem 1 _ 7 rfl i hi
    rw [addr_add] at h4
    unfold memByte at h4
    unfold bt
    rw [h4]
    rcases Nat.lt_or_ge i 4 with h3 | h3
    · rw [w1 i h3]
      exact (by decide : ∀ j < 4, (byteOf (BitVec.ofNat 64 779448419) j).toNat ≠ 47) i h3
    · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
      rw [w2 j (by omega)]
      exact (by decide : ∀ j < 3, (byteOf (BitVec.ofNat 64 2019650862) (1 + j)).toNat ≠ 47) j (by omega)
  have hF : FB rt S σ0 tb R m0 l (l.fs m0) 8 C P (E + BitVec.ofNat 64 7) D Q 0#64 e st1.data := by
    refine ⟨hv, ⟨h1e, ?_, fun i h3 h4 ↦ ?_⟩, by omega⟩
    · rw [← hsl]
      unfold bt
      rw [h1.keepsW he hC ⟨_, hb, Hrk.inRange_at (hC.blkRd hb).2 (show e < C.toNat by omega)⟩ fun hq ↦ ?_]
      have h3 : (P + BitVec.ofNat 64 E.toNat).toNat ≤ (P + BitVec.ofNat 64 e).toNat := ((Sym.inRange_iff hrg).mp hq).1
      have h5 : P.toNat + C.toNat ≤ 2 ^ 64 := (hC.blkRd hb).2
      have hP : ∀ x < C.toNat, (P + BitVec.ofNat 64 x).toNat = P.toNat + x := fun x hx ↦ by
        rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]
      rw [hP _ (by omega), hP _ (by omega)] at h3
      omega
    · have h5 := hby (i - E.toNat) (by omega)
      rwa [show E.toNat + (i - E.toNat) = i by omega] at h5
  refine Eventually.bind (file_run hp hd.memcpy hd.openC hd.cstrOpen hd.fileRead hd.close he hS hl hF
    ((h1.hm.rg .rbp _ rfl).trans (ev _))
    (by rw [show reg st1.data .rbx = reg st.data .rbx from h1.hm.rg .rbx _ rfl, hbx, nE])
    ((h1.hm.rg .r15 _ rfl).trans h15) h1.pc) fun st2 h2 ↦ ?_
  rcases h2 with ⟨h2, D2, Q2, N2, h3⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  rcases h2 with h2 | h2
  · exact e1866_run hp hd he hS h3 hn h2
  refine Eventually.bind (parse_run hp hd.memchr he hS h3 h2) fun st3 h4 ↦ ?_
  rcases h4 with ⟨h4 | h4, h5⟩ | h4
  · exact e1866_run hp hd he hS h5 hn h4
  · exact (e2351_run hp hd he hS h5.pv h4).mono fun _ h ↦ .inl h
  · exact .done _ (.inl (.inr h4))

/-- **Room for `cpu.max`.** -/
theorem e1743_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hl : l.Ok m0) (h : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data) (hbx : reg st.data .rbx = E)
    (h15 : reg st.data .r15 = P) (hax : reg st.data .rax = C) (hE : E.toNat = e + 1) (h1e : 1 ≤ e)
    (hsl : bt st.data.dmem (P + BitVec.ofNat 64 e) = 47) (hn : e ≤ n) (hpc : st.pc = Host.addrOf (k + 1743)) :
    Eventually (step1 Host.exe) (Next2 rt S k σ0 tb R m0 l n) st := by
  have hS1 : fsz ≤ S := by omega
  have hle := h.le
  have es : ∀ ret, ((Sym.bin .sub .W64 (.reg .rax) (.reg .rbx)).eval (cenv m0 [] [] st.data ret)).toNat =
      C.toNat - E.toNat := fun ret ↦ by rw [sub64, cenv_reg, cenv_reg, hax, hbx, nsub hle]
  refine h.go0 hp w1743 he hS1 hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have ebx := (h1.hm.rg .rbx _ rfl).trans hbx
    have e15 := (h1.hm.rg .r15 _ rfl).trans h15
  · have h2 := ule64 h1.hc.1
    rw [es] at h2
    have h2 : C.toNat - E.toNat ≤ 6 := h2
    refine (h1.pv rfl 8 rfl).go0 hp w2192 he hS1 h1.pc 2199 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st2 h3 ↦ ?_, trivial⟩
    refine Eventually.bind ((h3.pv rfl 0 rfl).reserve (n := 7) hd.reserve he hS h3.pc (h3.hm.rg .rdi _ rfl)
      ((h3.hm.rg .rsi _ rfl).trans ebx) (congrArg BitVec.toNat (h3.hm.rg .rdx _ rfl)) (h3.hm.rg .rcx _ rfl)
      (h3.hm.rg .r8 _ rfl) (by omega) fun h ↦ absurd h (by decide)) fun st3 h4 ↦ ?_
    rcases h4 with ⟨g1, _, C', P', g3, g4, g5⟩ | h4
    swap
    · exact .done _ (.inl (.inr h4))
    refine g3.go0 hp w2199 he hS1 g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st4 h5 ↦ ?_, trivial⟩
    refine e1747_run hp hd he hS hl (h5.pv rfl 8 rfl) ((h5.hm.rg .rbx _ rfl).trans (g3.ld (by simp)))
      ((h5.hm.rg .r15 _ rfl).trans (g3.ld (by simp))) g4 hE h1e ?_ hn h5.pc
    obtain ⟨σ, hC⟩ := h.cr
    obtain ⟨σ1, hC1⟩ := (h1.pv rfl 8 rfl).cr
    rw [← hsl]
    unfold bt
    rw [h5.ro rfl, g5 e (by omega), h3.same0.bytes hC1 mem_path e (by omega), h1.ro rfl]
  · have h2 := ugt64 h1.hc.1
    rw [es] at h2
    have h2 : 6 < C.toNat - E.toNat := h2
    exact e1747_run hp hd he hS hl (h1.pv rfl 8 rfl) ebx e15 (by omega) hE h1e (by rw [h1.ro rfl]; exact hsl) hn h1.pc

/-- **A `/` is written.** -/
theorem e1735_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hl : l.Ok m0) (h : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data) (hbx : reg st.data .rbx = E)
    (h15 : reg st.data .r15 = P) (hax : reg st.data .rax = C) (hlt : E.toNat < C.toNat) (h0 : 0 < E.toNat)
    (hpc : st.pc = Host.addrOf (k + 1735)) : Eventually (step1 Host.exe) (Next2 rt S k σ0 tb R m0 l E.toNat) st := by
  have hCl := C.isLt
  have nE : (E + BitVec.ofNat 64 1).toNat = E.toNat + 1 := ninc (by omega)
  have ev : ∀ Ws ret, (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval (cenv m0 Ws [] st.data ret) =
      E + BitVec.ofNat 64 1 := fun _ _ ↦ add64.trans (congrArg (· + BitVec.ofNat 64 1) hbx)
  refine h.goW hp w1735 he (by omega) hpc 0 (by decide +kernel) (by decide) (o := E.toNat) hlt (fun ret ↦ alias0 (by
    rw [add64, cenv_reg, cenv_reg, h15, hbx, ofNat_self])) [(0, 40, 48), (1, 0, 1)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  refine e1743_run hp hd he hS hl (h1.pvE 8 (.bin .add .W64 (.reg .rbx) (.lit 1)) _ rfl (by decide +kernel) (ev _ _)
    (by rw [nE]; exact hlt)) ((h1.hm.rg .rbx _ rfl).trans (ev _ _)) ((h1.hm.rg .r15 _ rfl).trans h15)
    ((h1.hm.rg .rax _ rfl).trans hax) nE h0 ?_ (Nat.le_refl _) h1.pc
  have h2 := byte_written h1.hm (r := 1) (o := 0) (n := 1) (i := 0) (sz := 1) rfl (by decide) (v := .lit 47)
    (by decide +kernel) (by decide)
  rw [show P + BitVec.ofNat 64 E.toNat + BitVec.ofNat 64 (0 + 0) = P + BitVec.ofNat 64 E.toNat from BitVec.add_zero _]
    at h2
  unfold bt
  rw [h2]
  exact (by decide : (byteOf (BitVec.ofNat 64 47) 0).toNat = 47)

/-- **One parent.** -/
theorem parent2_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hl : l.Ok m0) {μ : Nat} (h : AtHead2 rt S k σ0 tb R m0 l μ st) :
    Eventually (step1 Host.exe) (fun st' ↦ QuotaEnd rt S k σ0 tb R m0 st' ∨
      ∃ μ' < μ, AtHead2 rt S k σ0 tb R m0 l μ' st') st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨hpc, C, P, E, D, Q, N, h, hμ⟩ := h
  refine h.go0 hp w1718 he hS1 hpc 1726 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have ebx : reg st1.data .rbx = E := (h1.hm.rg .rbx _ rfl).trans (h.ld (by simp))
  have e15 : reg st1.data .r15 = P := (h1.hm.rg .r15 _ rfl).trans (h.ld (by simp))
  refine Eventually.bind (hv.starts hd.startsWith he hS h1.pc ((h1.hm.rg .rdi _ rfl).trans (h.ld (by simp)))
    ((h1.hm.rg .rsi _ rfl).trans (h.ld (by simp))) (q := (Kraken.label! cgroupDir).toBitVec) (n := 14)
    (h1.hm.rg .rdx _ rfl) (congrArg BitVec.toNat (h1.hm.rg .rcx _ rfl)) fun σ hC ↦
      hC.imgC he hS (own_img (l := cgroupDir) (n := 14) (by simp [topoImageOwn]))) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, g3, g4, g5⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  have ebx2 := (g1.2 .rbx rfl).trans ebx
  have e152 := (g1.2 .r15 rfl).trans e15
  -- The path starts with it, so it has a byte other than `/` and `.`.
  have ord : (reg st2.data .rax).toNat % 2 ^ 8 = 1 → PathOrd st.data.dmem P E.toNat := fun h3 ↦ by
    obtain ⟨σ1, hC1⟩ := hv.cr
    obtain ⟨σ, hC⟩ := h.cr
    have hle := h.le
    exact (pathOrd_eq fun i hi ↦ h1.same0.bytes hC mem_path i (by omega)).mp (g5 h3 (he.cstOrd hC1))
  refine g3.go0 hp w1726 he hS1 g1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st3 h3 ↦ (e2351_run hp hd he hS (h3.pv rfl 8 rfl) h3.pc).mono fun _ h ↦ .inl h, fun st3 h3 ↦ ?_,
      fun st3 h3 ↦ ?_, trivial⟩
  all_goals
    have ho := ord (al_one h3.hc.2.1 g4)
    have h0 : 0 < E.toNat := let ⟨i, hi, _⟩ := ho; Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  · have h4 : E = 0 := ebx2.symm.trans (zero64 h3.hc.1)
    rw [h4] at h0
    exact absurd h0 (Nat.lt_irrefl _)
  have hμ : μ = 2 * E.toNat + 1 := hμ.resolve_right fun h ↦ h.2 ho
  subst hμ
  refine Eventually.mono ?_ fun _ (h : Next2 rt S k σ0 tb R m0 l E.toNat _) ↦ h
  have hv3 := h3.pv rfl 8 rfl
  have hle := hv3.le
  have hEl := E.isLt
  have ebx3 := (h3.hm.rg .rbx _ rfl).trans ebx2
  have e153 := (h3.hm.rg .r15 _ rfl).trans e152
  have hE : BitVec.ofNat 64 (E.toNat - 1) = E + 18446744073709551615#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [nlit (by omega), nneg (N := 18446744073709551615) (j := 1) (by decide) (by decide) h0]
  -- The last byte is as it was.
  have hlast : st3.data.dmem.get? (P + BitVec.ofNat 64 (E.toNat - 1)) =
      st.data.dmem.get? (P + BitVec.ofNat 64 (E.toNat - 1)) := by
    obtain ⟨σ1, hC1⟩ := hv.cr
    obtain ⟨σ, hC⟩ := h.cr
    rw [h3.ro rfl, g2.bytes hC1 mem_path _ (by omega), h1.same0.bytes hC mem_path _ (by omega)]
  have hin : InBlks (pL C P D Q l.B) (P + BitVec.ofNat 64 (E.toNat - 1)) := by
    obtain ⟨σ, hC⟩ := hv3.cr
    obtain ⟨b, h4, h5⟩ := hC.in_buf (P := P) (c := C.toNat) (i := E.toNat - 1) mem_path (by omega)
    exact ⟨b, mem_path _ h4, h5⟩
  refine hv3.goR hp w1730 he hS1 h3.pc 0 (by decide +kernel) hin (fun ret ↦ alias0 (by
    rw [add64, add64, cenv_reg, cenv_reg, e153, ebx3, hE, BitVec.add_assoc]
    rfl)) [] (by decide +kernel) rfl (by decide +kernel) ⟨fun st4 h4 ↦ ?_, fun st4 h4 ↦ ?_, fun st4 h4 ↦ ?_, trivial⟩
  all_goals
    have hv4 := h4.pv rfl 8 rfl
    have ebx4 := (h4.hm.rg .rbx _ rfl).trans ebx3
    have e154 := (h4.hm.rg .r15 _ rfl).trans e153
    have eax4 := (h4.hm.rg .rax _ rfl).trans (hv3.ld (o := 24) (x := C) (by simp))
  · -- It ends in a `/`.
    have h5 : st3.data.dmem.get? (P + BitVec.ofNat 64 (E.toNat - 1)) = some 47 := by
      obtain ⟨σ, hC⟩ := hv3.cr
      have h6 := byte_found (env := cenv m0 [] [(P + BitVec.ofNat 64 (E.toNat - 1), 1)] st3.data
        (Host.addrOf (k + 0)).toBitVec) (r := 1) (c := 47)
        (by
          show (st3.data.dmem.get? (P + BitVec.ofNat 64 (E.toNat - 1) + 0#64)).isSome
          rw [BitVec.add_zero]
          exact (hC.body.blk_byte hin).1) (by rw [SBool.eval, h4.hc.1]; rfl)
      have h7 : st3.data.dmem.get? (P + BitVec.ofNat 64 (E.toNat - 1) + 0#64) = some 47 := h6
      rwa [BitVec.add_zero] at h7
    have h6 : bt st3.data.dmem (P + BitVec.ofNat 64 (E.toNat - 1)) = 47 := by
      unfold bt
      rw [h5]
      rfl
    -- It is not the only byte.
    have h2E : 2 ≤ E.toNat := by
      refine Nat.lt_of_le_of_ne h0 fun h7 ↦ ?_
      obtain ⟨i, hi, h8, -⟩ := ho
      refine h8 ?_
      rw [show i = E.toNat - 1 by omega]
      rw [← h6]
      unfold bt
      rw [hlast]
    exact e1743_run hp hd he hS hl hv4 ebx4 e154 eax4 (e := E.toNat - 1) (by omega) (by omega)
      (by rw [h4.ro rfl]; exact h6) (by omega) h4.pc
  · -- The buffer is full.
    have h5 : C = E := (hv3.ld (o := 24) (x := C) (by simp)).symm.trans
      ((of_decide_eq_true (eq64.symm.trans h4.hc.1)).trans ebx3)
    refine hv4.go0 hp w2296 he hS1 h4.pc 2303 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
      (by decide +kernel) ⟨fun st5 h6 ↦ ?_, trivial⟩
    refine Eventually.bind ((h6.pv rfl 0 rfl).reserve (n := 1) hd.reserve he hS h6.pc (h6.hm.rg .rdi _ rfl)
      ((h6.hm.rg .rsi _ rfl).trans ebx4) (congrArg BitVec.toNat (h6.hm.rg .rdx _ rfl)) (h6.hm.rg .rcx _ rfl)
      (h6.hm.rg .r8 _ rfl) (by rw [h5]; exact Nat.lt_succ_self _) fun h ↦ absurd h (by decide)) fun st6 h7 ↦ ?_
    rcases h7 with ⟨f1, _, C', P', f3, f4, _⟩ | h7
    swap
    · exact .done _ (.inl (.inr h7))
    refine f3.go0 hp w2303 he hS1 f1.1 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
      ⟨fun st7 h8 ↦ ?_, trivial⟩
    exact e1735_run hp hd he hS hl (h8.pv rfl 8 rfl) ((h8.hm.rg .rbx _ rfl).trans (f3.ld (by simp)))
      ((h8.hm.rg .r15 _ rfl).trans (f3.ld (by simp))) ((h8.hm.rg .rax _ rfl).trans (f3.ld (by simp))) f4 h0 h8.pc
  · refine e1735_run hp hd he hS hl hv4 ebx4 e154 eax4 (Nat.lt_of_le_of_ne hle fun h5 ↦ ?_) h0 h4.pc
    exact of_decide_eq_false (eq64.symm.trans h4.hc.1) ((hv3.ld (o := 24) (x := C) (by simp)).trans
      ((BitVec.eq_of_toNat_eq h5).symm.trans ebx3.symm))

/-- **The parents**, from directive `1718`. -/
theorem parents2_run (hp : NativeRustcX64.Placed code k) (hd : QuotaDeps rt S' tb) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hl : l.Ok m0) (h : PV rt S σ0 tb R m0 l.B l.ws 8 C P E D Q N st.data) (hpc : st.pc = Host.addrOf (k + 1718)) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st :=
  loop (fun μ s ↦ AtHead2 rt S k σ0 tb R m0 l μ s) (fun _ _ hs ↦ parent2_run hp hd he hS hl hs) (n := 2 * E.toNat + 1)
    ⟨hpc, C, P, E, D, Q, N, h, .inl rfl⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
