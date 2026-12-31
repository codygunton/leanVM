module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Mount.Const
public import ProverAsm.Runtime.X64.Topology.Mount.Contract
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota.Path

/-!
# `quota_v1` in `perf_cores`: the state

For each of three places (two constants and `find_mountpoint`'s answer) the code appends the cgroup's path to the mount
point and asks whether the directory exists (`Quota1/Find.lean`). From the one that does, it reads the quota of each
parent up to the mount point (`Quota1/Parents.lean`).

- `Mnt`: the mount point, `K` bytes at `M`: a constant of the image, or a block of `kb` bytes, which is freed if its
  capacity `cr` is positive. It has a byte other than `/` and `.`.
- `JS`: the state while it is held: the path, the text, and in the registers the mount point's length and capacity and
  the length of the rest `rp` of the cgroup's path.
- `TryEnd`: what one place reaches: the directory at `1597`, none at `1442`, or a stop.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt PopSpec popLabel)

@[expose] public section

/-- **What the segment gets**: the cgroup's path, `len` bytes at `ag` of `cg`, and the cgroup file's buffer. -/
structure JU where
  (len cb pb cg ag : BitVec 64)

/-- **The mount point** (`M`, `K`, its capacity `cr`, its block's size `kb`), the rest of the cgroup's path (`rl` bytes
at `rp`), and the place `i`. -/
structure JV where
  (M K cr rp rl : BitVec 64)
  (kb i : Nat)

/-- The blocks besides the path and the text, before a mount point. -/
abbrev JU.B (u : JU) : List Blk := endB u.cb u.pb u.cg u.ag

/-- The words, before a mount point. -/
abbrev JU.ws (u : JU) : List (Nat × BitVec 64) := (16, u.len) :: endW u.cb u.pb u.cg u.ag

/-- The blocks with the mount point's. -/
abbrev JV.B (v : JV) (u : JU) : List Blk := bufBlk v.M v.kb ++ u.B

/-- The words with the mount point's. -/
abbrev JV.ws (v : JV) (u : JU) : List (Nat × BitVec 64) := (56, v.rp) :: (64, v.M) :: u.ws

/-- **A mount point.** -/
structure Mnt [Kraken.Labels] (m : MachineData) (v : JV) : Prop where
  cap : (v.cr.toNat = v.kb ∧ v.kb < 2 ^ 63) ∨ (v.cr = 18446744073709551615#64 ∧ v.kb = 0)
  at_ : v.K.toNat ≤ v.kb ∨ ∃ n, (v.M, n) ∈ topoImageReads ∧ v.K.toNat ≤ n
  ord : PathOrd m.dmem v.M v.K.toNat

/-- **The state while a mount point is held.** -/
structure JS [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (u : JU) (v : JV) (d : Nat) (C P E D Q N : BitVec 64) (m : MachineData) : Prop where
  pv : PV rt S σ0 tb R m0 (v.B u) (v.ws u) d C P E D Q N m
  mt : Mnt m v
  r12 : reg m .r12 = v.K
  r14 : reg m .r14 = v.cr
  rest : ∃ o : Nat, v.rp = u.ag + BitVec.ofNat 64 o ∧ o + v.rl.toNat ≤ u.cg.toNat

/-- The registers between the calls: the rest's length and the place. -/
def JR (v : JV) (m : MachineData) : Prop := reg m .rbx = v.rl ∧ reg m .r15 = BitVec.ofNat 64 (8 * v.i)

/-- **The state between the calls**, while a mount point is held. -/
def JB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (u : JU) (v : JV) (d : Nat) (C P E D Q N : BitVec 64) (m : MachineData) : Prop :=
  JS rt S σ0 tb R m0 u v d C P E D Q N m ∧ JR v m

/-- **The directory exists**: at `1597`. -/
def MountFound [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (u : JU) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1597) ∧ ∃ v C P E D Q N, JS rt S σ0 tb R m0 u v 8 C P E D Q N st.data

/-- **It does not**: at `1442`, the place `i` done. -/
def Miss [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (u : JU)
    (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1442) ∧ reg st.data .r15 = BitVec.ofNat 64 (8 * i) ∧
    ∃ C P E D Q N, PV rt S σ0 tb R m0 u.B u.ws 8 C P E D Q N st.data ∧ reg st.data .rbp = P

/-- What one place reaches. -/
def TryEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (u : JU)
    (i : Nat) (st : MachineState) : Prop :=
  MountFound rt S k σ0 tb R m0 u st ∨ Miss rt S k σ0 tb R m0 u i st ∨ TopoStop st

/-- **The two file names' bytes** at the entry: "cpu.cfs_quota_us" and "cpu.cfs_period_us". -/
def quotaName : List UInt8 := [99, 112, 117, 46, 99, 102, 115, 95, 113, 117, 111, 116, 97, 95, 117, 115]
def periodName : List UInt8 := [99, 112, 117, 46, 99, 102, 115, 95, 112, 101, 114, 105, 111, 100, 95, 117, 115]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' d : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m' : MachineData} {u : JU} {v : JV} {C P E D Q N : BitVec 64} {ex : List (Nat × BitVec 64)}

/-- A mount point of `2 ^ 61` bytes is in a block. -/
theorem Mnt.big (h : Mnt m v) (h1 : 2 ^ 61 ≤ v.K.toNat) : ∃ b ∈ pL C P D Q (v.B u), 2 ^ 61 ≤ b.2 := by
  rcases h.at_ with h2 | ⟨n, h2, h3⟩
  · exact ⟨(v.M, v.kb), List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_buf (by omega)))),
      by simp only; omega⟩
  · have h4 := img_lt h2
    simp only at h4
    omega

/-- A rest of `2 ^ 61` bytes is in a block. -/
theorem JS.big_rest (h : JS rt S σ0 tb R m0 u v d C P E D Q N m) (h1 : 2 ^ 61 ≤ v.rl.toNat) :
    ∃ b ∈ pL C P D Q (v.B u), 2 ^ 61 ≤ b.2 :=
  let ⟨o, _, h2⟩ := h.rest
  ⟨(u.ag, u.cg.toNat), List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (mem_buf (by omega))))), by simp only; omega⟩

theorem Mnt.pos (h : Mnt m v) : 0 < v.K.toNat :=
  let ⟨i, hi, _⟩ := h.ord
  Nat.lt_of_le_of_lt (Nat.zero_le i) hi

omit [Kraken.Labels] in
theorem JU.wk (u : JU) : ∀ q ∈ u.ws, q.1 ∈ PerfCores.wk := fun q hq ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

omit [Kraken.Labels] in
theorem JV.wk (v : JV) (u : JU) : ∀ q ∈ v.ws u, q.1 ∈ PerfCores.wk := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  rcases List.mem_cons.mp hq with rfl | hq
  · simp
  · exact u.wk q hq

/-- **The mount point through a stretch** that leaves its block as it is. -/
theorem Mnt.move {d' : Nat} {σ' : RtState} {L' : List Blk} {ex' : List (Nat × BitVec 64)} (h : Mnt m v)
    (he : Ent rt S σ0 tb m0) (hC : Cr rt S σ0 tb R m0 d σ L ex m) (hC' : Cr rt S σ0 tb R m0 d' σ' L' ex' m')
    (hb : ∀ b ∈ bufBlk v.M v.kb, b ∈ L) (hk : SameB (bufBlk v.M v.kb) m m') : Mnt m' v := by
  refine ⟨h.cap, h.at_, (pathOrd_eq fun i hi ↦ ?_).mpr h.ord⟩
  rcases h.at_ with h1 | ⟨n, h1, h2⟩
  · exact hk _ (hC.in_buf hb (by omega))
  · exact (he.img_get hC'.body h1 (i := i) (by simp only; omega)).trans
      (he.img_get hC.body h1 (i := i) (by simp only; omega)).symm

/-- The mount point as a callee's bytes. -/
theorem Mnt.caller (h : Mnt m v) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 0 σ L ex m)
    (hb : ∀ b ∈ bufBlk v.M v.kb, b ∈ L) : CallerBytes σ S' m v.M v.K.toNat := by
  rcases h.at_ with h1 | ⟨n, h1, h2⟩
  · have := (hC.bufC (o := 0) (n := v.K.toNat) he hS hb (by omega)).1
    rwa [BitVec.add_zero] at this
  · have := callerBytes_part (hC.imgC he hS h1) (o := 0) (k := v.K.toNat) (by simp only; omega) (by decide)
    rwa [BitVec.add_zero] at this

/-- The mount point is not in the path's buffer. -/
theorem JS.mnt_off (h : JS rt S σ0 tb R m0 u v d C P E D Q N m) (he : Ent rt S σ0 tb m0) :
    ∀ i < v.K.toNat, ¬ InBlks (bufBlk P C.toNat) (v.M + BitVec.ofNat 64 i) := fun i hi hp ↦ by
  obtain ⟨σ, hC⟩ := h.pv.cr
  rcases h.mt.at_ with h1 | ⟨n, h1, h2⟩
  · refine hC.apart2 (tk := bufBlk P C.toNat) (.refl _) hp ?_
    obtain ⟨b, h3, h4⟩ := hC.in_buf (P := v.M) (c := v.kb) (i := i)
      (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) (by omega)
    exact ⟨b, List.mem_append_right _ (List.mem_append_left _ h3), h4⟩
  · obtain ⟨b, h3, h4⟩ := hp
    exact he.named_zone (.inl ⟨_, h1, Hrk.inRange_at (he.img.1 _ h1).2.1 (show i < n by omega)⟩)
      (hC.body.zone _ ⟨b, mem_path _ h3, h4⟩)

/-- **The state after a stretch** that keeps the mount point's block and registers. -/
theorem JS.move {d' : Nat} {C' P' E' D' Q' N' : BitVec 64} (h : JS rt S σ0 tb R m0 u v d C P E D Q N m)
    (he : Ent rt S σ0 tb m0) (hv : PV rt S σ0 tb R m0 (v.B u) (v.ws u) d' C' P' E' D' Q' N' m')
    (hk : SameB (v.B u) m m') (h12 : reg m' .r12 = reg m .r12) (h14 : reg m' .r14 = reg m .r14) :
    JS rt S σ0 tb R m0 u v d' C' P' E' D' Q' N' m' := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  obtain ⟨σ', hC'⟩ := hv.cr
  exact ⟨hv, h.mt.move he hC hC' (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ h))) (hk.sub fun _ h ↦ List.mem_append_left _ h), h12.trans h.r12, h14.trans h.r14, h.rest⟩

/-- A byte of the cgroup's path is one of the function's. -/
theorem JS.rest_in (h : JS rt S σ0 tb R m0 u v d C P E D Q N m) {i : Nat} (hi : i < v.rl.toNat) :
    InBlks (bufBlk u.ag u.cg.toNat) (v.rp + BitVec.ofNat 64 i) := by
  obtain ⟨σ, hC⟩ := h.pv.cr
  obtain ⟨o, h1, h2⟩ := h.rest
  rw [h1, addr_add]
  exact hC.in_buf (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ h)))) (by omega)

/-- **The test of the mount point's capacity**: it is not positive. -/
theorem mnt_cap {env : Env} {r : Reg64} (h : (v.cr.toNat = v.kb ∧ v.kb < 2 ^ 63) ∨
      (v.cr = 18446744073709551615#64 ∧ v.kb = 0)) (hr : env.regs r = v.cr) :
    (SBool.or (.not (.beq (.msb .W64 (.bin .and .W64 (.reg r) (.reg r))) (.lit false)))
      (.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0))).eval env = decide (v.kb = 0) := by
  have e1 : (SBool.msb .W64 (.bin .and .W64 (.reg r) (.reg r))).eval env = decide (2 ^ 63 ≤ v.cr.toNat) := by
    rw [SBool.eval, low_W64, BitVec.msb_eq_decide, and64]
    show decide (2 ^ 63 ≤ (env.regs r).toNat) = _
    rw [hr]
  have e2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval env = decide (v.cr = 0#64) := by
    rw [eq64, and64]
    show decide (env.regs r = _) = _
    rw [hr]
    rfl
  rw [SBool.eval, SBool.eval, SBool.eval, e1, e2, SBool.eval]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, decide_eq_false (by omega)]
    by_cases h0 : v.kb = 0
    · rw [decide_eq_true h0, decide_eq_true (BitVec.eq_of_toNat_eq (show v.cr.toNat = (0#64).toNat from h1.trans h0))]
      rfl
    · rw [decide_eq_false h0, decide_eq_false fun h3 ↦ h0 (by rw [← h1, h3]; rfl)]
      rfl
  · rw [h1, h2]
    decide

omit [Kraken.Labels] in
/-- The mount point's block first. -/
theorem mnt_perm : (pL C P D Q (v.B u)).Perm (bufBlk v.M v.kb ++ pL C P D Q u.B) :=
  ((List.perm_append_comm_assoc _ _ _).append_left _).trans (List.perm_append_comm_assoc _ _ _)

end

section
variable [Host] {rt : Runtime} {S k j : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData} {u : JU}
  {v : JV} {C P E D Q N C' P' E' : BitVec 64} {st st' : MachineState}

/-- The state after a walk. -/
theorem JB.walk (h : JB rt S σ0 tb R m0 u v 8 C P E D Q N st.data) (he : Ent rt S σ0 tb m0) {d : Nat} {Ws : List Blk}
    {lim : List (Nat × Nat × Nat)} {env : Env} {lf : Leaf}
    (h1 : PLf rt S σ0 tb R m0 (v.B u) (v.ws u) C P E D Q N Ws lim env k st.data lf st')
    (henv : ∀ r, env.regs r = reg st.data r) (hv : PV rt S σ0 tb R m0 (v.B u) (v.ws u) d C P E' D Q N st'.data)
    (hk : SameB (bufBlk Q D.toNat ++ v.B u) st.data st'.data) (hr : keepsAll [.r12, .r14, .rbx, .r15] lf.S = true) :
    JB rt S σ0 tb R m0 u v d C P E' D Q N st'.data := by
  have e : ∀ r ∈ [Reg64.r12, .r14, .rbx, .r15], reg st'.data r = reg st.data r := fun r hx ↦
    (h1.hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hr r hx))).trans (henv r)
  exact ⟨h.1.move he hv (hk.sub fun _ h ↦ List.mem_append_right _ h) (e _ (by simp)) (e _ (by simp)),
    (e _ (by simp)).trans h.2.1, (e _ (by simp)).trans h.2.2⟩

/-- The state after a call. -/
theorem JB.ret {d : Nat} (h : JB rt S σ0 tb R m0 u v d C P E D Q N st.data) (he : Ent rt S σ0 tb m0)
    (hr : Ret k j st st') (hv : PV rt S σ0 tb R m0 (v.B u) (v.ws u) 8 C' P' E' D Q N st'.data)
    (hk : SameB (bufBlk Q D.toNat ++ v.B u) st.data st'.data) : JB rt S σ0 tb R m0 u v 8 C' P' E' D Q N st'.data :=
  ⟨h.1.move he hv (hk.sub fun _ h ↦ List.mem_append_right _ h) (hr.2 _ rfl) (hr.2 _ rfl),
    (hr.2 _ rfl).trans h.2.1, (hr.2 _ rfl).trans h.2.2⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
