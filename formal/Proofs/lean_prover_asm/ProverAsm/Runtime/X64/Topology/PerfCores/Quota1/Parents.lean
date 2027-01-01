module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota1.State
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `quota_v1` in `perf_cores`: the parents

From directive `1597`: while the path starts with the mount point, the two quota files of the directory are read and the
path's last name is dropped. If the mount point has a byte other than `/` and `.`, the loop ends: so has the path that
starts with it, and `PathBuf::pop` makes such a path shorter (`parents_run`). If it has none, the loop may not end, and
the run stops at the first call of `starts_with` (`TopologyInitEnd.mount`). `free_run`: the blocks are freed.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt PopSpec popLabel)
open ProverAsm.Runtime.Topo.PathFwd (StartsWithSpec startsWithLabel)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **The loop's head**, at `1611`: `μ` is twice the path's length, and one more if the path may have a byte other than
`/` and `.`. -/
def AtHead [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (u : JU)
    (v : JV) (μ : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1611) ∧ ∃ C P E D Q N, JS rt S σ0 tb R m0 u v 8 C P E D Q N st.data ∧
    reg st.data .r15 = v.M ∧
      (μ = 2 * E.toNat + 1 ∨ (μ = 2 * E.toNat ∧ ¬ PathOrd st.data.dmem P E.toNat))

end

set_option Elab.async false

sym_walk w1597 := run code jumpTargets [1611] 1597 frameS
sym_walk w1605 := run code jumpTargets [] 1605 frameS
sym_walk w1608 := run code jumpTargets [] 1608 frameS
sym_walk w1611 := run code jumpTargets [] 1611 frameS
sym_walk w1618 := run code jumpTargets [1646] 1618 frameS
sym_walk w1625 := run code jumpTargets [] 1625 frameS
sym_walk w1632 := run code jumpTargets [1604, 1608, 1644] 1632 frameS
sym_walk w1645 := run code jumpTargets [] 1645 frameS
sym_walk w1646 := run code jumpTargets [1651] 1646 (slotS "free")
sym_walk w1651 := run code jumpTargets [1656] 1651 (slotS "free")
sym_walk w1656 := run code jumpTargets [2362] 1656 (slotS "free")

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {u : JU}
  {v : JV} {C P E D Q N : BitVec 64} {st : MachineState}

omit [Host] in
/-- **The bytes of a path with no name** are `/` or `.`. -/
theorem noName_byte {d : DataMem} {p : BitVec 64} {n i : Nat} (h : ¬ PathOrd d p n) (hi : i < n) :
    ∃ c, d.get? (p + BitVec.ofNat 64 i) = some c ∧ (c = 47 ∨ c = 46) := by
  have h1 : bt d (p + BitVec.ofNat 64 i) = 47 ∨ bt d (p + BitVec.ofNat 64 i) = 46 :=
    Classical.byContradiction fun h2 ↦ h ⟨i, hi, fun h3 ↦ h2 (.inl h3), fun h3 ↦ h2 (.inr h3)⟩
  unfold bt at h1
  cases hc : d.get? (p + BitVec.ofNat 64 i) with
  | none => rw [hc] at h1; exact absurd h1 (by decide)
  | some c =>
    rw [hc] at h1
    exact ⟨c, rfl, h1.imp (fun h ↦ UInt8.toNat_inj.mp h) fun h ↦ UInt8.toNat_inj.mp h⟩

/-- **The end**: the text, the path and the cgroup's path are freed. -/
theorem free_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data) (hb : reg st.data .rbp = P)
    (hpc : st.pc = Host.addrOf (k + 1651)) : Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  obtain ⟨σ, hC⟩ := h.cr
  have hin : ∀ q ∈ vecW 24 C P E ++ u.ws, q.1 ∈ [24, 32, 40] ++ PerfCores.wk := fun q hq ↦ by
    rw [List.mem_append] at hq ⊢
    refine hq.imp (fun hq ↦ ?_) (u.wk q)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hend : ∀ q ∈ endW u.cb u.pb u.cg u.ag, q.1 ∈ PerfCores.wk := fun q hq ↦ u.wk q (List.mem_cons_of_mem _ hq)
  refine Eventually.bind (Cr.freeIf (L' := bufBlk P C.toNat ++ u.B) (ex' := vecW 24 C P E ++ u.ws) hp w1651 hfr he hS hC
    hpc (List.perm_append_comm_assoc _ _ _) (fun _ ↦ cap_zero (h.ld (x := D) (by simp))) (fun _ ↦ h.ld (x := Q)
        (by simp))
    rfl rfl rfl [.rbp] (by decide) (by decide +kernel) (fun q hq ↦ ?_) (missOk_in hin (by decide +kernel))
    (keptOk_in hin (by decide +kernel))) fun st1 ⟨g1, ⟨σ1, hC1⟩, g3, _⟩ ↦ ?_
  · rw [List.mem_append] at hq
    exact hq.elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  refine Eventually.bind (Cr.freeIf (L' := u.B) (ex' := endW u.cb u.pb u.cg u.ag) hp w1656 hfr he hS hC1 (g1.elim id id)
    (.refl _) (fun _ ↦ cap_zero (hC1.fr.load (x := C) (List.mem_append_left _ (by simp))))
    (fun _ ↦ (cenv_reg _).trans ((g3 .rbp (by simp)).trans hb)) rfl rfl rfl [] (by decide) (by decide +kernel)
    (fun q hq ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hq)) (missOk_in hend (by decide +kernel))
    (keptOk_in hend (by decide +kernel))) fun st2 ⟨g4, ⟨σ2, hC2⟩, _, _⟩ ↦ ?_
  exact close_run hp hfr he hS hC2 (g4.elim id id)

/-- **The path no longer starts with the mount point.** -/
theorem e1646_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JS rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h15 : reg st.data .r15 = v.M) (hb : reg st.data .rbp = P)
    (hpc : st.pc = Host.addrOf (k + 1646)) : Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  refine Eventually.bind (Cr.freeIf (L' := pL C P D Q u.B) (ex' := pW C P E D Q N u.ws) hp w1646 hfr he hS hC hpc
    mnt_perm (fun _ ↦ mnt_cap h.mt.cap h.r14) (fun _ ↦ (cenv_reg _).trans h15) rfl rfl rfl [.rbp] (by decide)
    (by decide +kernel) (pW_sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (missOk_in (in24 u.wk) (by decide +kernel)) (keptOk_in (in24 u.wk) (by decide +kernel)))
    fun st1 ⟨g1, g2, g3, _⟩ ↦ ?_
  exact free_run hp hfr he hS ⟨g2, h.pv.le, h.pv.le2, u.wk⟩ ((g3 .rbp (by simp)).trans hb) (g1.elim id id)

/-- **The last name is dropped**: the path is shorter than the `n` bytes before, or it is as long and has only `/` and
`.`. -/
theorem pop_run (hpo : PopSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JS rt S σ0 tb R m0 u v 0 C P E D Q N st.data) (h15 : reg st.data .r15 = v.M)
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 24) {n : Nat} (hn : E.toNat ≤ n)
    (hpc : st.pc = Kraken.label! popLabel ∧ retOf st.data = Host.addrOf (k + 1611)) :
    Eventually (step1 Host.exe) (fun st' ↦ TopoOut rt st' ∨ ∃ μ < 2 * n + 1, AtHead rt S k σ0 tb R m0 u v μ st') st := by
  refine (h.pv.pop hpo he hS hpc hdi).mono fun st1 h1 ↦ h1.symm.imp id fun ⟨g1, g2, E', g3, g4, g5, _⟩ ↦ ?_
  have hJ := h.move g3 (g1.2 _ rfl)
      (g1.2 _ rfl)
  have e15 := (g1.2 .r15 rfl).trans h15
  by_cases h2 : E'.toNat < n
  · exact ⟨_, by omega, g1.1, C, P, E', D, Q, N, hJ, e15, .inl rfl⟩
  · refine ⟨2 * E'.toNat, by omega, g1.1, C, P, E', D, Q, N, hJ, e15, .inr ⟨rfl, fun h3 ↦ g5 (by omega) ?_⟩⟩
    obtain ⟨σ, hC⟩ := h.pv.cr
    have h4 : E'.toNat = E.toNat := by omega
    have hle := h.pv.le
    rw [h4] at h3
    exact (pathOrd_eq fun i hi ↦ g2.bytes hC mem_path i (by omega)).mp h3

/-- **After the two files**: the quotient, if the period is not `0`, then the parent. -/
theorem e1632_run (hp : NativeRustcX64.Placed code k) (hpo : PopSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : JS rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (h15 : reg st.data .r15 = v.M) {n : Nat} (hn : E.toNat ≤ n)
    (hpc : st.pc = Host.addrOf (k + 1632)) :
    Eventually (step1 Host.exe) (fun st' ↦ TopoOut rt st' ∨ ∃ μ < 2 * n + 1, AtHead rt S k σ0 tb R m0 u v μ st') st := by
  have hm : ∀ {st1 : MachineState}, JS rt S σ0 tb R m0 u v 8 C P E D Q N st1.data → reg st1.data .r15 = v.M →
      (st1.pc = Host.addrOf (k + 1605) ∨ st1.pc = Host.addrOf (k + 1608) ∨ st1.pc = Host.addrOf (k + 1645)) →
      Eventually (step1 Host.exe) (fun st' ↦ TopoOut rt st' ∨ ∃ μ < 2 * n + 1, AtHead rt S k σ0 tb R m0 u v μ st') st1 := by
    intro st1 h1 e15 hs
    have go : ∀ {i : Nat} {lv : List Leaf} (_ : run code jumpTargets [] i frameS = some lv)
        (_ : st1.pc = Host.addrOf (k + i)) (_ : retsTo 1611 lv = true)
        (_ : (lv.all fun lf ↦ writesWithin lf.S [(0, 0, 8)]) = true)
        (_ : (lv.all fun lf ↦ decide (lf.S.reg .rsp = some (.ptr 0 ((0 : Nat) : Int))) &&
          decide (lf.S.reg .rdi = some (.ptr 0 ((24 : Nat) : Int))) && keepsAll [.r12, .r14, .r15] lf.S &&
          decide (lf.stop = .call popLabel 1611)) = true),
        Eventually (step1 Host.exe) (fun st' ↦ TopoOut rt st' ∨ ∃ μ < 2 * n + 1, AtHead rt S k σ0 tb R m0 u v μ st')
            st1 := by
      intro i lv hw hs hj hl ho
      refine h1.pv.go0 hp hw he (by omega) hs 1611 hj [(0, 0, 8)] hl rfl (by decide +kernel)
        (allOf_of_forall fun lf hlf st2 h2 ↦ ?_)
      have h3 := List.all_eq_true.mp ho lf hlf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h3
      have r : ∀ r ∈ [Reg64.r12, .r14, .r15], reg st2.data r = reg st1.data r := fun r hx ↦
        h2.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp r3 r hx))
      have hc := h2.pc
      rw [r4] at hc
      exact pop_run hpo he hS (h1.move (h2.pv rfl 0 r1) (r _ (by simp)) (r _ (by simp))) ((r _ (by simp)).trans e15) (h2.hm.regs .rdi _ r2)
        hn hc
    rcases hs with hs | hs | hs
    · exact go w1605 hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact go w1608 hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact go w1645 hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
  -- After a division.
  have dv : ∀ {i : Nat} {w : Width} {st1 : MachineState}, JS rt S σ0 tb R m0 u v 8 C P E D Q N st1.data →
      reg st1.data .r15 = v.M → (w = .W32 ∨ w = .W64) → ProverX64V3Clmul.Pool.TopologyPerfCores.code[i]? = some (divDir
          w .rcx) → reg st1.data .rdx = 0#64 →
      low w (reg st1.data .rcx) ≠ 0 → st1.pc = Host.addrOf (k + i) → (i = 1604 ∨ i = 1644) →
      Eventually (step1 Host.exe) (fun st' ↦ TopoOut rt st' ∨ ∃ μ < 2 * n + 1, AtHead rt S k σ0 tb R m0 u v μ st') st1 := by
    intro i w st1 h1 e15 hw hd hdx hcx hs hi
    refine Eventually.bind (div_run hp hw hd hdx hcx hs) fun st2 ⟨g1, g2⟩ ↦ ?_
    refine hm (h1.move (h1.pv.kp g2 rfl) (g2.regs _ rfl) (g2.regs _ rfl))
      ((g2.regs _ rfl).trans e15) ?_
    rcases hi with rfl | rfl
    · exact .inl g1
    · exact .inr (.inr g1)
  have hne : ∀ {ret : BitVec 64} {a x : Sym}, (SBool.cmp .eq .W8 (.bin .and .W8 a (.bin .merge .W8 x (.ite (.not (.cmp
      .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval
        (cenv m0 [] [] st.data ret) = false → reg st.data .rdx ≠ 0 := fun {ret a x} h1 h2 ↦ by
    have e1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
        (cenv m0 [] [] st.data ret) = true := by
      rw [eq64, and64]
      exact decide_eq_true h2
    rw [and_flag (by rw [Sym.eval, SBool.eval, e1]; rfl)] at h1
    exact absurd h1 (by decide)
  refine h.pv.go0 hp w1632 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hJ := h.move (h1.pv rfl 8 rfl)
      (h1.hm.regs .r12 _ rfl) (h1.hm.regs .r14 _ rfl)
    have e15 := (h1.hm.regs .r15 _ rfl).trans h15
  · exact hm hJ e15 (.inr (.inl h1.pc))
  · have e2 := hne h1.hc.2.1
    exact dv hJ e15 (.inr rfl) (by decide +kernel) (h1.hm.regs .rdx _ rfl)
      (by rw [low_W64, show reg st1.data .rcx = reg st.data .rdx from h1.hm.regs .rcx _ rfl]; exact e2) h1.pc (.inl rfl)
  · have e2 := hne h1.hc.2.1
    have e3 := high_zero (not_false h1.hc.1)
    exact dv hJ e15 (.inl rfl) (by decide +kernel) (h1.hm.regs .rdx _ rfl)
      (by rw [show reg st1.data .rcx = reg st.data .rdx from h1.hm.regs .rcx _ rfl]; exact low32_ne e3.1 e2)
          h1.pc (.inr rfl)

/-- **One parent.** -/
theorem parent_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hpo : PopSpec rt S') (hst : StartsWithSpec rt S')
    (hqr : QuotaReadSpec rt S' tb) (hn1 : BytesAt m0.dmem (Kraken.label!
        ".Lanon.d74135bdccc798679365a46b1d65ca28.480").toBitVec
      quotaName) (hn2 : BytesAt m0.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.481").toBitVec
          periodName)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {μ : Nat} (h : AtHead rt S k σ0 tb R m0 u v μ st) :
    Eventually (step1 Host.exe) (fun st' ↦ QuotaEnd rt S k σ0 tb R m0 st' ∨
      ∃ μ' < μ, AtHead rt S k σ0 tb R m0 u v μ' st') st := by
  obtain ⟨hpc, C, P, E, D, Q, N, h, h15, hμ⟩ := h
  refine h.pv.go0 hp w1611 he (by omega) hpc 1618 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, trivial⟩
  have hv := h1.pv rfl 0 rfl
  have hJ := h.move hv
    (h1.hm.regs .r12 _ rfl) (h1.hm.regs .r14 _ rfl)
  have ebp : reg st1.data .rbp = P := (h1.hm.regs .rbp _ rfl).trans (h.pv.ld (by simp))
  have e15 := (h1.hm.regs .r15 _ rfl).trans h15
  by_cases ho0 : PathOrd st1.data.dmem v.M v.K.toNat
  swap
  · have e2 : reg st1.data .rdx = v.M := (h1.hm.regs .rdx _ rfl).trans h15
    have e3 := congrArg BitVec.toNat ((h1.hm.regs .rcx _ rfl).trans h.r12)
    refine .done _ (.inl (.inr (.mount h1.pc.1 fun i hi ↦ ?_)))
    rw [e2]
    exact noName_byte ho0 (Nat.lt_of_lt_of_eq hi e3)
  refine Eventually.bind (hv.starts hst he hS h1.pc ((h1.hm.regs .rdi _ rfl).trans (h.pv.ld (by simp)))
    ((h1.hm.regs .rsi _ rfl).trans (h.pv.ld (by simp))) (q := v.M) (n := v.K.toNat) ((h1.hm.regs .rdx _ rfl).trans h15)
    (congrArg BitVec.toNat ((h1.hm.regs .rcx _ rfl).trans h.r12)) fun σ hC ↦ hJ.mt.caller he hS hC fun _ h ↦
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g1, g2, g3, g4, g5⟩ | h2
  swap
  · exact .done _ (.inl (.inr h2))
  have hJ2 := hJ.move g3 (g1.2 _ rfl)
      (g1.2 _ rfl)
  have ebp2 := (g1.2 .rbp rfl).trans ebp
  have e152 := (g1.2 .r15 rfl).trans e15
  refine g3.go0 hp w1618 he (by omega) g1.1 1625 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · exact (e1646_run hp hfr he hS (hJ2.move (h3.pv rfl 8 rfl) (h3.hm.regs .r12 _ rfl) (h3.hm.regs .r14 _ rfl)) ((h3.hm.regs .r15 _ rfl).trans e152)
      ((h3.hm.regs .rbp _ rfl).trans ebp2) h3.pc).mono fun _ h ↦ .inl h
  -- The path starts with the mount point, so it has a byte other than `/` and `.`.
  have ho1 : PathOrd st1.data.dmem P E.toNat := g5 (al_one h3.hc.1 g4) ho0
  have ho : PathOrd st.data.dmem P E.toNat := by
    obtain ⟨σ, hC⟩ := h.pv.cr
    have hle := h.pv.le
    exact (pathOrd_eq fun i hi ↦ h1.same0.bytes hC mem_path i (by omega)).mp ho1
  have hμ : μ = 2 * E.toNat + 1 := hμ.resolve_right fun h ↦ h.2 ho
  have hpos : 0 < E.toNat := let ⟨i, hi, _⟩ := ho; Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  subst hμ
  -- The two files.
  have hv3 := h3.pv rfl 0 rfl
  have hJ3 := hJ2.move hv3
    (h3.hm.regs .r12 _ rfl) (h3.hm.regs .r14 _ rfl)
  refine Eventually.bind (hv3.quota hqr he hS h3.pc (h3.hm.regs .rdi _ rfl) (h3.hm.regs .rsi _ rfl) (bs := quotaName)
    (h3.hm.regs .rdx _ rfl) (congrArg BitVec.toNat (h3.hm.regs .rcx _ rfl)) (by simp [topoImageOwn, quotaName])
    (by decide) hn1 (by decide)) fun st4 h4 ↦ ?_
  rcases h4 with ⟨f1, f2, C4, P4, E4, D4, Q4, N4, f3, f4⟩ | h4
  swap
  · exact .done _ (.inl (.inr h4))
  have hJ4 := hJ3.move f3 (f1.2 _ rfl) (f1.2 _ rfl)
  have e154 := (f1.2 .r15 rfl).trans ((h3.hm.regs .r15 _ rfl).trans e152)
  refine f3.go0 hp w1625 he (by omega) f1.1 1632 (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl
    (by decide +kernel) ⟨fun st5 h5 ↦ ?_, trivial⟩
  have hv5 := h5.pv rfl 0 rfl
  have hJ5 := hJ4.move hv5
    (h5.hm.regs .r12 _ rfl) (h5.hm.regs .r14 _ rfl)
  refine Eventually.bind (hv5.quota hqr he hS h5.pc (h5.hm.regs .rdi _ rfl) (h5.hm.regs .rsi _ rfl) (bs := periodName)
    (h5.hm.regs .rdx _ rfl) (congrArg BitVec.toNat (h5.hm.regs .rcx _ rfl)) (by simp [topoImageOwn, periodName])
    (by decide) hn2 (by decide)) fun st6 h6 ↦ ?_
  rcases h6 with ⟨d1, d2, C6, P6, E6, D6, Q6, N6, d3, d4⟩ | h6
  swap
  · exact .done _ (.inl (.inr h6))
  exact (e1632_run hp hpo he hS (hJ5.move d3 (d1.2 _ rfl) (d1.2 _ rfl))
    ((d1.2 .r15 rfl).trans ((h5.hm.regs .r15 _ rfl).trans e154)) (n := E.toNat) (by omega) d1.1).mono fun _ h ↦
      h.imp .inr id

/-- **The parents**, from the directory that exists. -/
theorem parents_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hpo : PopSpec rt S') (hst : StartsWithSpec rt S')
    (hqr : QuotaReadSpec rt S' tb) (hn1 : BytesAt m0.dmem (Kraken.label!
        ".Lanon.d74135bdccc798679365a46b1d65ca28.480").toBitVec
      quotaName) (hn2 : BytesAt m0.dmem (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.481").toBitVec
          periodName)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (h : MountFound rt S k σ0 tb R m0 u st) :
    Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  obtain ⟨hpc, v, C, P, E, D, Q, N, h⟩ := h
  refine h.pv.go0 hp w1597 he (by omega) hpc 0 (by decide +kernel) [] (by decide +kernel) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, trivial⟩
  exact loop (fun μ s ↦ AtHead rt S k σ0 tb R m0 u v μ s)
    (fun _ _ hs ↦ parent_run hp hfr hpo hst hqr hn1 hn2 he hS hs) (n := 2 * E.toNat + 1)
    ⟨h1.pc, C, P, E, D, Q, N, h.move (h1.pv rfl 8 rfl) (h1.hm.regs .r12 _ rfl) (h1.hm.regs .r14 _ rfl),
      (h1.hm.regs .r15 _ rfl).trans (h.pv.ld (by simp)), .inl rfl⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
