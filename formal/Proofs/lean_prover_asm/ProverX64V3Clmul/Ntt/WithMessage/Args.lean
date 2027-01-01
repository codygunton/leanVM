module

public import ProverX64V3Clmul.Ntt.WithMessage.Facts
public import ProverX64V3Clmul.Ntt.DeepMsg.AloneEnd
public import ProverX64V3Clmul.Ntt.Transform.DpRows
public import ProverX64V3Clmul.Ntt.Transform.MdRows
public import ProverAsm.Commit.X64.RunLayers.Layout
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: its job

- `WCall.msgArgs`: the job's numbers and addresses. Its words are in the frame (`FrameWords`).
- `WCall.Pre.shape`, `WCall.Pre.need`, `WCall.Pre.blk`: the job's numbers, and the rows of a task: the sink's block of the
  encode is the task's rows after the deep layers, on the message's replicas.
- `MsgByte`: what a byte that the claims read is at the entry. `WCall.Pre.byte`: each of them is so.
- `msg_at`: the premises of the closure's proof (`MsgAt`) for a dispatch of the job.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.DeepMsg (MsgArgs MsgAt replicas)

set_option Elab.async false

@[expose] public section

namespace WCall

variable (c : WCall)

/-- The frame's address at the offset `o`. -/
def fr (o : Nat) : BitVec 64 := c.base + BitVec.ofNat 64 o

/-- The pass's plan: every layer is deep. -/
def plan : ProverAsm.Model.Ntt.Plan := ⟨c.a.N, c.a.numNtts, c.a.start, c.a.start, planFit (2 ^ 17) c.a.numNtts⟩

/-- **The job.** -/
def msgArgs : MsgArgs where
  p := c.plan
  lt := c.k
  lm := c.a.N - c.a.start
  msg := c.a.rows
  env := c.fr 128
  a0 := c.fr 80
  out := c.fr 112
  a2 := c.fr 104
  mp := c.a.msgPtr
  ntt := reg c.m0 .rsi
  ev := c.ev
  tb := c.tb
  a6 := c.fr 56
  a7 := c.fr 64
  a8 := c.fr 72
  a9 := c.fr 88
  a10 := c.fr 224
  a11 := c.fr 96
  s := c.a.sink

/-- **The rows that the sink has for the block from row `b`.** -/
abbrev blk : Nat → List K := blockRows c.a.N c.a.start c.a.numNtts c.k c.a.enc.lane

end WCall

/-- **The job's words in the frame**: the environment, and what it points to. -/
structure FrameWords (c : WCall) (d : DataMem) : Prop where
  env : WordsAt d (c.fr 128) [(0, (c.fr 80).toNat), (8, (c.fr 112).toNat), (16, (c.fr 104).toNat), (24, c.a.msgPtr.toNat),
    (32, c.a.rows.length), (40, (reg c.m0 .rsi).toNat), (48, (c.fr 56).toNat), (56, (c.fr 64).toNat), (64, (c.fr 72).toNat),
    (72, (c.fr 88).toNat), (80, (c.fr 224).toNat), (88, (c.fr 96).toNat)]
  nums : WordsAt d c.base [(56, c.a.N), (64, c.a.numNtts), (72, c.a.start), (80, c.a.numNtts * 2 ^ c.k), (88, c.a.N - c.k),
    (96, c.k), (104, c.a.rows.length), (224, c.a.sink.data.toNat), (232, c.a.sink.vtable.toNat)]
  out : d.get? (c.fr 120) = some 2

/-- **A byte that the claims read**, at the entry: in the frame's words of the job, or off the call's stack; none of the
runtime's, the scratches', the pool's or the sink's; in no GOT slot but those of the closure's calls. -/
structure MsgByte [Kraken.Labels] (c : WCall) (q : BitVec 64) : Prop where
  stk : scratchRet c.m0 c.S q → c.base.toNat + 56 ≤ q.toNat ∧ q.toNat < c.base.toNat + 240
  own : ¬ c.σ.own q
  scr : ¬ InRegions (c.sc.regions c.T) q
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  some : (c.m0.dmem.get? q).isSome
  job : ¬ JobByte c.J c.H c.m0.dmem q
  fresh : ¬ c.j.Fresh q
  got : GotApart q 1 ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- The regions that the claims read and the call never writes: the message, the sink's `call` slot, `SCRATCH`'s
`tls_index` and the tables. -/
def WCall.ins [Kraken.Labels] (c : WCall) : List (BitVec 64 × Nat) :=
  [(c.a.msgPtr, 8 * c.a.rows.length), (c.a.sink.vtable + BitVec.ofNat 64 vtableCall, 8),
    (addrOf scratchTlsIndexLabel, 16)] ++ (nttRegions (reg c.m0 .rsi) c.ev c.tb c.a.N ++ tableRegions runLayersTables)

end

public section

theorem closure_code_0 : ProverX64V3Clmul.Ntt.WithMessageClosure1.code[0]? = some (.label closureLabel) := by
  decide +kernel

section
variable [Kraken.Labels] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {exe : Executable} {q : BitVec 64}

omit [Kraken.Labels] in
/-- A list of words is data memory. -/
theorem ks_mapped {d : DataMem} {x : BitVec 64} {xs : List K} (h : KsAt d x xs) : Mapped d x (8 * xs.length) :=
  fun i hi => by rw [h.2 i (by rwa [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes])]; rfl

omit [Kraken.Labels] in
/-- The table's regions are data memory. -/
theorem ntt_maps {d : DataMem} {x ev tb : BitVec 64} {dim : Nat} (h : NttAt d x ev tb dim) :
    ∀ r ∈ nttRegions x ev tb dim, Mapped d r.1 r.2 := by
  intro r hr
  simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ProverAsm.Commit.X64.RunLayers.ntt_mapped h
  · exact ks_mapped h.1.2
  · have e : 8 * (nttTables dim).length = tableBytes * dim := by
      rw [ProverAsm.Commit.X64.RunLayers.length_nttTables, ← Nat.mul_assoc]
    have hm := ks_mapped h.2.2
    rwa [e] at hm

namespace WCall.Pre

variable (p : c.Pre StpS Bad exe)
include p

/-! ## The numbers -/

theorem k_eq : c.k = max (c.a.N - c.a.start) (min (planFit (2 ^ 17) c.a.numNtts) (c.a.N - planParLog c.T c.a.N)) := by
  have hp : planDeepStart c.T c.a.N c.a.numNtts c.a.start = c.a.start := p.plan
  show chosenLog c.T c.a.N c.a.numNtts c.a.start = _
  unfold chosenLog
  dsimp only
  rw [hp, ite_eq_left ⟨p.rate.1, p.rate.2.1⟩]

theorem k_ge : c.a.N - c.a.start ≤ c.k := by
  rw [p.k_eq]
  exact Nat.le_max_left _ _

theorem k_le : c.k ≤ c.a.N := by
  rw [p.k_eq]
  exact Nat.max_le.2 ⟨Nat.sub_le _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)⟩

theorem k_small : c.k ≤ 18 := by
  have a := ProverAsm.Commit.X64.Keep.planFit_lt (w := 2 ^ 18) (rw := c.a.numNtts) (by decide)
  have b := ProverAsm.Commit.X64.Keep.planFit_lt (w := 2 ^ 17) (rw := c.a.numNtts) (by decide)
  have h1 : c.a.N - c.a.start ≤ 18 := by
    have hp := p.plan
    unfold planDeepStart at hp
    dsimp only at hp
    split at hp <;> omega
  rw [p.k_eq]
  exact Nat.max_le.2 ⟨h1, Nat.le_trans (Nat.min_le_left _ _) (by omega)⟩

/-- **The job's shape.** -/
theorem shape : c.msgArgs.Shape := by
  have h48 := p.rate.2.2
  refine ⟨p.k_ge, p.k_le, show c.a.N ≤ 63 by omega, Nat.lt_of_le_of_lt (Nat.zero_le _) p.rate.2.1, Nat.le_of_lt p.rate.2.1,
    p.k_ge, p.len, p.lanes.1, ?_⟩
  have h1 := p.lanes.2
  have h2 : 2 ^ c.a.N ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) h48
  show c.a.numNtts * 2 ^ c.a.N ≤ 2 ^ 60
  have := Nat.mul_le_mul h1 h2
  omega

/-- A task's rows take few lines. -/
theorem need : c.msgArgs.need < 2 ^ 55 := by
  have h3 := Nat.mul_le_mul p.lanes.2 (Nat.pow_le_pow_right (n := 2) (by decide) p.k_small)
  show (c.a.numNtts * 2 ^ c.k + 7) / 8 < 2 ^ 55
  omega

/-- The domain is the tasks' blocks. -/
theorem dom : c.tasks * 2 ^ c.k = 2 ^ c.a.N := by
  unfold WCall.tasks
  rw [← Nat.pow_add, Nat.sub_add_cancel p.k_le]

theorem tasks_div : 2 ^ c.a.N / 2 ^ c.k = c.tasks := by
  rw [← p.dom, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The sink's block of a task** is the task's rows after the deep layers, on the message's replicas. -/
theorem blk {i : Nat} (hi : i < c.tasks) :
    c.blk (i * 2 ^ c.k) = deepRows c.plan c.k i (replicas c.a.rows c.a.numNtts (c.a.N - c.a.start)) := by
  have S := p.shape
  have hm : i * 2 ^ c.k + 2 ^ c.k ≤ 2 ^ c.a.N := by
    have := Nat.mul_le_mul_right (2 ^ c.k) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul, p.dom] at this
    exact this
  refine ProverX64V3Clmul.Ntt.Transform.blockRows_deep c.plan (held := 2 ^ c.a.N) (first := 0) (Nat.le_refl _) S.deep S.dim S.sub
    (Nat.dvd_zero _) (Nat.pow_dvd_pow 2 p.k_le) (by rw [Nat.zero_add]; exact Nat.le_refl _) (Nat.zero_le _) (by omega)
    fun q _ hq l hl => ?_
  have hr : q % 2 ^ (c.a.N - c.a.start) < 2 ^ (c.a.N - c.a.start) := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine Eq.trans ?_ (ProverX64V3Clmul.Ntt.Transform.beforeDeepAt_start c.a.N c.a.start c.a.enc.lane (by omega) l).symm
  exact (rowsAsLanes_lane (rows := c.a.rows) hl hr).symm

/-! ## The bytes that the claims read -/

/-- A byte of the frame is on the call's stack. -/
theorem fr_stk (hS : 296 ≤ c.S) {o : Nat} (ho : o < 304) : scratchRet c.m0 c.S (c.fr o) ∧
    (c.fr o).toNat = c.base.toNat + o := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, -⟩ := p.geo
  have e : (c.fr o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  exact ⟨p.stk_iff.2 (by omega), e⟩

omit [Kraken.Labels] p in
/-- A byte of a range of the frame. -/
theorem fr_in {o n : Nat} (hq : InRange (c.fr o) n q) :
    ∃ i, o ≤ i ∧ i < o + n ∧ q = c.fr i := by
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  have hlt : (q - c.fr o).toNat < n := hq
  refine ⟨o + (q - c.fr o).toNat, by omega, by omega, ?_⟩
  refine e.trans ?_
  unfold WCall.fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit p in
/-- **Where a byte that the claims read is.** -/
theorem cases (hq : InRegions c.msgArgs.rs q) :
    (∃ i, 56 ≤ i ∧ i < 240 ∧ q = c.fr i) ∨ InRegions c.ins q := by
  obtain ⟨r, hr, hq⟩ := hq
  have fr : ∀ {o n : Nat}, 56 ≤ o ∧ o + n ≤ 240 → InRange (c.fr o) n q → ∃ i, 56 ≤ i ∧ i < 240 ∧ q = c.fr i :=
    fun h hq => by
      obtain ⟨i, h1, h2, h3⟩ := fr_in hq
      exact ⟨i, by omega, by omega, h3⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [WCall.msgArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr ⟨_, List.mem_append_left _ List.mem_cons_self, hq⟩
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
    · exact .inr ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hq⟩
  · exact .inr ⟨r, List.mem_append_right _ hr, hq⟩

omit p in
/-- The inputs are regions of the arguments or read-only ones. -/
theorem ins_mem {r : BitVec 64 × Nat} (hr : r ∈ c.ins) : r ∈ c.args ∨ r ∈ c.ros := by
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inl (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inl (List.mem_append_right _ hr)
    · exact .inr (List.mem_append_left _ hr)

/-- The arguments' bytes are data memory, and so are the read-only ones. -/
theorem ins_some (hq : InRegions c.ins q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact BarFix.mapped (ks_mapped p.msg) hq
    · exact BarFix.mapped p.sinkSlot.1.1 hq
    · exact BarFix.mapped p.scratchIndex.1 hq
  · rcases List.mem_append.mp hr with hr | hr
    · exact BarFix.mapped (ntt_maps p.ntt r hr) hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact BarFix.mapped (fun i hi => by rw [(p.tables t ht).1.1 i hi]; rfl) hq

/-- **An input's byte.** -/
theorem ins_off (hq : InRegions c.ins q) : (¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
    ¬ InRegions (c.sc.regions c.T) q) ∧ ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
      ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := by
  obtain ⟨r, hr, hq⟩ := hq
  have hm : InRegions (c.args ++ c.ros) q := (ins_mem hr).elim (fun h => ⟨r, List.mem_append_left _ h, hq⟩)
    fun h => ⟨r, List.mem_append_right _ h, hq⟩
  refine ⟨(ins_mem hr).elim (fun h => p.arg_off ⟨r, h, hq⟩) fun h => p.ro_off ⟨r, h, hq⟩, fun h => (p.pool_off h).2.2.2.2 hm,
    p.inputs q ?_⟩
  rwa [List.append_assoc]

/-- **Each byte that the claims read.** -/
theorem byte (hS : 296 ≤ c.S) (hq : c.msgArgs.R q) : MsgByte c q := by
  rcases hq with hq | ⟨l, hl, hq⟩
  · rcases cases hq with ⟨i, h1, h2, rfl⟩ | hq
    · obtain ⟨hs, e⟩ := p.fr_stk hS (o := i) (by omega)
      obtain ⟨s1, -, s3⟩ := p.stack _ hs
      exact ⟨fun _ => by omega, p.stk_own hs, fun hx => p.scrStack _ hx hs, fun hx => (p.pool_off hx).1 hs, p.stk_some hs,
        s1, s3, .inl (p.stk_got hs)⟩
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := p.ins_off hq
      exact ⟨fun hx => absurd hx h1, h2, h4, h5, p.ins_some hq, h6, h7, .inl h3⟩
  · have hsym : l ∈ runtimeSyms := by
      simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    have hi : (q - gotAddr l).toNat < 8 := hq
    have e := ProverAsm.Runtime.eq_add_of_inRange hq
    have hng : ¬ GotApart q 1 := fun ha => ha l hsym _ hi (by
      rw [← e]
      exact BarFix.self q)
    have hG := p.runtime.2.2.2.2.1
    obtain ⟨hw, -, hown⟩ := hG.1 l hsym
    refine ⟨fun hx => absurd (by rwa [← e]) (p.runtime.2.2.2.2.2 l hsym _ hi), ?_, fun ⟨r, hr, hx⟩ => hng ?_,
      fun hx => hng (p.pool_off hx).2.2.1, BarFix.mapped hw.1 hq, fun hx => hng ?_, p.got l hsym q hq, .inr ⟨l, hl, hq⟩⟩
    · rw [e]
      exact hown _ hi
    · obtain ⟨i, hi', hr⟩ := List.mem_flatMap.mp hr
      have hi' := List.mem_range.mp hi'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact gotApart_one (p.poolReady.2.1 i hi').1 hx
      · obtain rfl := List.mem_singleton.mp hr
        exact (line_byte p.poolReady.1.2.2.2.1 p.runtime.2.2.1 hG hi' hx).2.1
    · rcases hx with hx | ⟨b, hb, hx⟩
      · exact (p.jobGot q hx).1
      · exact gotApart_one (hG.2.1 b (p.heap.2.1 b hb).1) hx

/-- No region of the job has a byte in a GOT slot. -/
theorem rs_got (hS : 296 ≤ c.S) (hq : InRegions c.msgArgs.rs q) : GotApart q 1 := by
  rcases cases hq with ⟨i, h1, h2, rfl⟩ | hq
  · exact p.stk_got (p.fr_stk hS (by omega)).1
  · exact (p.ins_off hq).1.2.2.1

/-- **No region of the job wraps around.** -/
theorem nw (hS : 296 ≤ c.S) : ∀ r ∈ c.msgArgs.rs, NoWrap r.1 r.2 := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, -⟩ := p.geo
  have fr : ∀ {o n : Nat}, o + n ≤ 304 → NoWrap (c.fr o) n := fun {o n} h => by
    by_cases hn : o < 304
    · unfold NoWrap
      rw [(p.fr_stk hS hn).2]
      omega
    · obtain rfl : n = 0 := by omega
      unfold NoWrap
      have := (c.fr o).isLt
      omega
  have ins : ∀ r ∈ c.ins, NoWrap r.1 r.2 := fun r hr => (ins_mem hr).elim (fun h => (p.regions.1.1 r h).1.1)
    fun h => (p.regions.2.1 r h).1.1
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [WCall.msgArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact ins _ (List.mem_append_left _ List.mem_cons_self)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · exact ins _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ins _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact ins r (List.mem_append_right _ hr)

/-- **The job's words** in a memory that has the frame's words and the inputs of the entry. -/
theorem words (hS : 296 ≤ c.S) {d : DataMem} (h : FrameWords c d) (hin : ∀ q, InRegions c.ins q → d.get? q = c.m0.dmem.get? q) :
    c.msgArgs.Words d := by
  have inp : ∀ r ∈ c.ins, ∀ i < r.2, d.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => hin _ ⟨r, hr, ProverAsm.Runtime.inRange_ofLt hi⟩
  have num : ∀ {o v : Nat}, (o, v) ∈ [(56, c.a.N), (64, c.a.numNtts), (72, c.a.start), (80, c.a.numNtts * 2 ^ c.k),
      (88, c.a.N - c.k), (96, c.k), (104, c.a.rows.length), (224, c.a.sink.data.toNat), (232, c.a.sink.vtable.toNat)] →
      UsizeAt d (c.fr o) v := fun hm => h.nums _ hm
  have n56 := num (o := 56) (v := c.a.N) (by simp)
  have n64 := num (o := 64) (v := c.a.numNtts) (by simp)
  have n72 := num (o := 72) (v := c.a.start) (by simp)
  have n80 := num (o := 80) (v := c.a.numNtts * 2 ^ c.k) (by simp)
  have n88 := num (o := 88) (v := c.a.N - c.k) (by simp)
  have n96 := num (o := 96) (v := c.k) (by simp)
  have n104 := num (o := 104) (v := c.a.rows.length) (by simp)
  have n224 := num (o := 224) (v := c.a.sink.data.toNat) (by simp)
  have n232 := num (o := 232) (v := c.a.sink.vtable.toNat) (by simp)
  exact {
    env := h.env
    task := n80
    out := fun i hi => by
      obtain rfl : i = 0 := by
        have : i < 1 := hi
        omega
      show d.get? (c.fr 112 + BitVec.ofNat 64 8 + BitVec.ofNat 64 0) = _
      rw [show c.fr 112 + BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = c.fr 120 by unfold WCall.fr; bv_omega]
      exact h.out
    block := n104
    msg := ProverAsm.Commit.X64.Keep.ksAt_agree p.msg fun x hx => hin x ⟨_, List.mem_append_left _ List.mem_cons_self, hx⟩
    logD := n56
    ntts := n64
    deep := n72
    outer := n88
    sink := n224
    vtable := by
      show UsizeAt d (c.fr 224 + BitVec.ofNat 64 8) _
      rw [show c.fr 224 + BitVec.ofNat 64 8 = c.fr 232 by unfold WCall.fr; bv_omega]
      exact n232
    logTask := n96
    slot := ⟨p.sinkSlot.1.of_agree (inp (_, 8) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))), p.sinkSlot.2⟩
    table := ProverAsm.Commit.X64.Keep.nttAt_agree p.ntt (p.nw hS (reg c.m0 .rsi, nttBytes) (List.mem_append_right _
      (List.mem_append_left _ List.mem_cons_self))) fun a ⟨r, hr, ha⟩ => hin a
        ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), ha⟩
    tabs := fun t ht i hi => by
      refine Eq.trans ?_ ((p.tables t ht).1.1 i hi)
      exact inp (addrOf t.1, t.2.length) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨t, ht, rfl⟩))) i hi }

end WCall.Pre

end

section
variable [Host] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {Loc : Type} {D : Disp} {P : SinkParts Loc}
  {kc ka kf kr N0 : Nat}

/-- **The premises of the closure's proof**, for each dispatch `D` of the job and each form `P` of the sink's code:

- `hd`: the bytes that the claims read, for the dispatch;
- `hin`, `he`, `hH`: the dispatch's memory has the inputs and the job's heap of the entry, and the job's words in the
  frame. -/
theorem msg_at (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (E : LocalJob.EntryOk D) (B : BarFix D)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st)
    (hrt : D.rt = c.rt) (hT : D.T ≤ c.T) (htb : D.tbs = c.sc.tbs) (hof : D.off = c.sc.off)
    (hj1 : D.job.entry = Kraken.label! closureLabel) (hj2 : D.job.data = c.fr 128) (hj3 : D.job.tasks = c.tasks)
    (hPS : P.S = c.Ss) (hPs : P.sink = c.a.sink) (hPj : P.j = c.j) (hPJ : P.J = c.J) (hPH : P.H = c.H) (hPf : P.first = 0)
    (hPk : P.k = c.k) (hPb : P.blk = c.blk) (h1 : c.Ss + 240 ≤ D.S) (h2 : c.rt.budget + 368 ≤ D.S)
    (h3 : c.rt.budget + N0 + 288 ≤ D.S) (hroom : ∀ w < D.T, D.S ≤ (D.stk w).toNat ∧ (D.stk w).toNat + 8 ≤ 2 ^ 64)
    (hbad : ∀ q, D.Stacks q → ¬ Bad q)
    (hd : ∀ q, c.msgArgs.R q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q)
    (hin : ∀ q, InRegions c.ins q → D.mem.get? q = c.m0.dmem.get? q) (he : FrameWords c D.mem)
    (hH : c.H D.mem = c.H c.m0.dmem) : MsgAt D c.msgArgs kc ka kf kr N0 P Bad := by
  have hb : ∀ q, c.msgArgs.R q → MsgByte c q := fun q hq => p.byte hS hq
  have tl : ∀ i < 16, D.mem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi => hin _
    ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      ProverAsm.Runtime.inRange_ofLt hi⟩
  exact
    { entryOk := E
      bar := B
      null := hnull
      code := hk
      reserve := hka
      grow := hkf
      register := hkr
      layers := hL
      entry := hj1.trans (hk.label closure_code_0)
      data := hj2
      tasks := hj3
      sink := hPs
      dataNe := p.sinkNe
      msgNe := p.msgNe
      small := p.need
      roomSink := by rw [hPS]; exact h1
      roomRt := by rw [hrt]; exact h2
      roomLay := by rw [hrt]; exact h3
      shape := p.shape
      nw := p.nw hS
      aligned := fun t ht => (p.tables t ht).1.2
      words := p.words hS he hin
      rs := fun q hq => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hd q hq
        exact ⟨a1, a2, a3, a4, a5, by rw [hPJ]; exact fun h => (hb q hq).job (.inl h)⟩
      heap := fun b hb' q hin' hq => by
        rw [hPH, hH] at hb'
        exact (hb q hq).job (.inr ⟨b, hb', hin'⟩)
      fresh := fun q hq => by
        rw [hPj]
        exact (hb q hq).fresh
      cellFresh := fun w hw q hq => by
        rw [hPj]
        rw [htb, hof] at hq
        exact (p.cells w (Nat.lt_of_lt_of_le hw hT) q hq).2
      cells := fun w hw => by
        rw [htb, hof]
        exact p.poolReady.2.1 w (Nat.lt_of_lt_of_le hw hT)
      tls := ⟨fun i hi => by rw [tl i hi]; exact p.scratchIndex.1 i hi, p.scratchIndex.2.1,
        p.scratchIndex.2.2.of_agree fun i hi => by
          have h := tl (8 + i) (by omega)
          rwa [show addrOf scratchTlsIndexLabel + BitVec.ofNat 64 (8 + i) =
            addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i by rw [BitVec.add_assoc, BitVec.ofNat_add]] at h⟩
      dtp := by
        rw [hof]
        exact p.dtpoff
      cxa := p.cxa
      first := hPf
      logRows := hPk
      blk := fun i hi => by
        rw [hj3] at hi
        rw [hPb, hPf, hPk, Nat.zero_add]
        exact p.blk hi
      room := hroom
      bad := hbad
      got := fun q hq => by
        rw [hPJ] at hq
        exact (p.jobGot q hq).1 }

end

end

#guard_axioms WCall.Pre.blk
#guard_axioms WCall.Pre.byte
#guard_axioms WCall.Pre.words
#guard_axioms msg_at

end ProverX64V3Clmul.Ntt.WithMessage
