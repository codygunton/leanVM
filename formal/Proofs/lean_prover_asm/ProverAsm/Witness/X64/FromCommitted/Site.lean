module

public import ProverAsm.Witness.X64.FromCommitted.After
public import ProverAsm.Witness.X64.Tramp.Fc.Env
import ProverAsm.Heavy

/-!
# `from_committed`: its job

`Fn.env`: the job's environment, in the frame. For a state before the tasks (`AtTasks`), and memory that has its bytes but the slot of a
call's return address: `env_ok`, `env_inv`: what the trampoline's claims ask; `job_byte`: a byte of the job is on the frame's words or off the
stack, nothing that the pool's threads use, off the runtime and mapped.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Witness.X64.Tramp.Fc (FcEnv fcRdTables)
open ProverAsm.Witness.X64.Lanes (tableAddr TablesIn InTables)

@[expose] public section

variable [Kraken.Labels]

/-- **The job's environment**: the closure's words in the frame, the slots' `Vec`. -/
def Fn.env (c : Fn) (ext sv : BitVec 64) : FcEnv where
  data := c.fr + 128#64
  c := c.fr + 88#64
  np := c.fr + 168#64
  dp := c.fr + 80#64
  sl := c.fr + 136#64
  cm := reg c.m .r8
  len := c.col.size
  n := 2 ^ c.sh.nLog
  depth := c.sh.depth
  ext := ext
  written := c.w
  cap := BitVec.ofNat 64 c.w
  arr := sv

end

public section

theorem rdTables_sub : ∀ t ∈ fcRdTables, (t.1, t.2.1) ∈ fromCommittedTables ∧
    (t.2.2 = 1 ∨ t.2.2 = tableAlign t.1 ∨ (t.1, t.2.2) ∈ fcAligns) := by decide +kernel

variable [Kraken.Labels] {c : Fn} {σ1 : RtState} {ext sv : BitVec 64} {s : MachineData} {d : DataMem} {q : BitVec 64}

/-- **A byte in the memory that the runtime could have at the entry** is nothing that the pool's threads use. -/
theorem Fn.Pre.rt_pool (hc : c.Pre) (h : RtMem c.σ c.T c.sc.lines c.m.dmem q) :
    ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) := fun hx ↦ by
  have hP := hc.poolReady
  obtain ⟨-, h2, -, h4, -⟩ := hc.reads hx
  have hm : (c.m.dmem.get? q).isSome := by
    rcases hx with hx | ⟨i, hi, ⟨hT, h0, ho, hx⟩ | hx⟩ | ⟨hT, hx⟩
    · exact PoolReady.reads_mapped hP (.inl hx)
    · have hl := ((hP.1.2.2.2.2.2.2.1 hT).2.2.1 i hi ho).1
      exact LocalJob.mapped_at (hc.2.2.1.2.2.1.2.2 _ hl).1 hx
    · exact ((hP.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hx)).1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := hc
      exact (hSA.2.2.2.2.2 hT).1 q (.inl hx)
  rcases h with hy | hy | ⟨i, hi, hy⟩
  · exact h2 hy
  · exact some_none hm hy
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩

/-- **What the pool has and reads at a later point**, it had at the entry, or its threads. -/
theorem Past.pool {l : Nat → BitVec 64 × Nat} {X : BitVec 64 → Prop} (P : Past c σ1 l s X)
    (h : PoolMem c.pool c.wp c.T s.dmem q ∨ PoolFixed c.T c.wp c.cell q) :
    DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q := by
  rcases h with h | (h | h | h) | h | ⟨hT, h⟩
  · rcases P.rt.2.2.2.1 q h with h' | ⟨i, h0, hi, hx⟩
    · exact .inl (.inl h')
    · exact .inr (.inr ⟨h.1, .inl ⟨i, h0, hi, .inl hx⟩⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · refine .inl (.inl ⟨hT, .inr (.inl ?_)⟩)
    have : workerBytes ≤ workerBytes * c.T := Nat.le_mul_of_pos_right _ (by omega)
    unfold InRange at *
    omega

/-- **A byte that no dispatch of the function writes**, seen from a point before the tasks: off the runtime. -/
theorem AtTasks.off (h : AtTasks c σ1 ext sv s) (hn : ¬ c.Disp q) (hg : GotApart q 1) :
    OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q :=
  ⟨fun ho ↦ hn (rtMem_disp (h.past.own ho)), hg, fun i hi hx ↦ hn (.inr (.inr (.inr (.inl ⟨i, hi, hx⟩))))⟩

/-- **A byte of one of the function's blocks**: off the runtime. -/
theorem AtTasks.block (h : AtTasks c σ1 ext sv s) (hc : c.Pre) {b : BitVec 64 × Nat} (hb : b ∈ c.blocks ext sv) (hq : InRange b.1 b.2 q) :
    OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome ∧ RtMem c.σ c.T c.sc.lines c.m.dmem q := by
  have hm : b ∈ σ1.live := h.live ▸ List.mem_append_left _ hb
  have hrt := h.past.rt.1
  have hla := hrt.2.1
  have htls := h.past.rt.2.2.1.1.2.2.2.1
  refine ⟨⟨?_, fun l hl i hi hx ↦ ?_, fun i hi hx ↦ ?_⟩, LocalJob.mapped_at (hla.2.2 b hm).1 hq, h.past.new hm (.inl (h.fresh hb)) hq⟩
  · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
    exact hla.1 b hm j hj
  · exact hrt.2.2.2.1 b hm l hl i hi (by rw [Tramp.inRange_one.mp hx]; exact hq)
  · obtain ⟨-, k2, -, -, -, -, k7⟩ := htls i hi
    rcases hx with hx | hx
    · exact k7 q (.inl hx) b hm hq
    · have hj' : 0 < (c.sc.lines i).2 := by
        unfold InRange at hx
        have hx : 0 < (lineBlock (c.sc.lines i)).2 := by omega
        unfold lineBlock lineBytes at hx
        exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
      have hl1 := (hc.poolReady.1.2.2.2.1 i hi).2.1 hj'
      exact live_not_both hla hm (k2 hj') (fun e ↦ h.fresh hb (e ▸ hl1)) hq hx

omit [Kraken.Labels] in
theorem Fn.ext_mem (hw : 0 < c.w) : (ext, 2560000 * c.w) ∈ c.blocks ext sv := by simp [Fn.blocks, hw]
omit [Kraken.Labels] in
theorem Fn.sv_mem (hw : 0 < c.w) : (sv, 16 * c.w) ∈ c.blocks ext sv := by simp [Fn.blocks, hw]

/-- The frame's place. -/
theorem Fn.Pre.fr_nat (hc : c.Pre) (h224 : 224 ≤ c.S) : c.fr.toNat + 232 ≤ 2 ^ 64 ∧ c.fr.toNat + 224 = (rspOf c.m).toNat ∧
    ∀ {o : Nat}, o < 232 → (c.fr + BitVec.ofNat 64 o).toNat = c.fr.toNat + o := by
  obtain ⟨h1, h2, -⟩ := Fn.stk_iff hc.2.2.1.1 h224 (q := 0)
  refine ⟨by omega, h1, fun {o} ho ↦ ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The environment's words**, by their place: the frame's words or a slot's. -/
theorem Fn.Pre.ws_cases (hc : c.Pre) {x : BitVec 64 × Nat} (hx : x ∈ (c.env ext sv).ws) :
    (∃ o v, (o, v) ∈ c.words ext sv ∧ 80 ≤ o ∧ o + 8 ≤ 176 ∧ x = (c.fr + BitVec.ofNat 64 o, v.toNat)) ∨
      ∃ g < c.w, x = (sv + BitVec.ofNat 64 (16 * g), (ext + BitVec.ofNat 64 (102400 * g)).toNat) ∨
        x = (sv + BitVec.ofNat 64 (16 * g + 8), 12800 * c.w) := by
  have hlen : c.col.size < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h9, -⟩ := hc
    rw [← h9]; exact (NativeRustcX64.reg c.m .r9).isLt
  have hd : c.sh.depth < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, h5, -⟩ := hc
    rw [← h5]; exact (NativeRustcX64.reg c.m .rdx).isLt
  have hn : 2 ^ c.sh.nLog < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hc.nLog_lt; omega)
  have hwl : c.w < 2 ^ 64 := by
    have hle : c.inst ≤ 2 ^ c.sh.nLog := by
      obtain ⟨-, -, -, -, -, -, -, -, hle, -⟩ := hc
      exact hle
    show (c.inst + 511) / 512 < _
    omega
  have fa : ∀ a b : Nat, c.fr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.fr + BitVec.ofNat 64 (a + b) := fun a b ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have num : ∀ n < 2 ^ 64, (BitVec.ofNat 64 n).toNat = n := fun n hn ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  simp only [FcEnv.ws, fromCommittedWords, slotsWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | ⟨g, hg, hx⟩
  · exact .inl ⟨128, c.fr + 88#64, by simp [Fn.words], by decide, by decide, rfl⟩
  · exact .inl ⟨88, NativeRustcX64.reg c.m .r8, by simp [Fn.words], by decide, by decide, rfl⟩
  · exact .inl ⟨96, BitVec.ofNat 64 c.col.size, by simp [Fn.words], by decide, by decide, Prod.ext (fa 88 8) (num _ hlen).symm⟩
  · exact .inl ⟨104, c.fr + 168#64, by simp [Fn.words], by decide, by decide, Prod.ext (fa 88 16) rfl⟩
  · exact .inl ⟨168, BitVec.ofNat 64 (2 ^ c.sh.nLog), by simp [Fn.words], by decide, by decide, Prod.ext rfl (num _ hn).symm⟩
  · exact .inl ⟨112, c.fr + 80#64, by simp [Fn.words], by decide, by decide, Prod.ext (fa 88 24) rfl⟩
  · exact .inl ⟨80, BitVec.ofNat 64 c.sh.depth, by simp [Fn.words], by decide, by decide, Prod.ext rfl (num _ hd).symm⟩
  · exact .inl ⟨120, c.fr + 136#64, by simp [Fn.words], by decide, by decide, Prod.ext (fa 88 32) rfl⟩
  · exact .inl ⟨136, BitVec.ofNat 64 c.w, by simp [Fn.words], by decide, by decide, rfl⟩
  · exact .inl ⟨144, sv, by simp [Fn.words], by decide, by decide, Prod.ext (fa 136 8) rfl⟩
  · exact .inl ⟨152, BitVec.ofNat 64 c.w, by simp [Fn.words], by decide, by decide, Prod.ext (fa 136 16) (num _ hwl).symm⟩
  · exact .inr ⟨g, hg, hx.imp id fun h ↦ h.trans (Prod.ext rfl (Nat.mul_comm _ _))⟩

/-- The bytes of a table that the job reads. -/
theorem Fn.tab_byte (h : InTables fcRdTables q) : ∃ t ∈ fromCommittedTables, InRange (addrOf t.1) t.2.length q := by
  obtain ⟨t, ht, hq⟩ := h
  exact ⟨_, (rdTables_sub t ht).1, hq⟩

theorem Fn.Pre.tab_mapped (hc : c.Pre) {t : Label × List UInt8} (ht : t ∈ fromCommittedTables) : Mapped c.m.dmem (addrOf t.1) t.2.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htab, -⟩ := hc
  exact fun i hi ↦ Option.isSome_iff_exists.mpr ⟨_, (htab t ht).1.1 i hi⟩

/-- A byte of the committed column that the tasks read, as one of the argument's. -/
theorem Fn.Pre.col_sub (hc : c.Pre) (h : InRange (NativeRustcX64.reg c.m .r8) (200 * 2 ^ c.sh.nLog) q) : InRange (NativeRustcX64.reg c.m .r8) (8 * c.col.size) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h25, -⟩ := hc
  have h25 : 25 * 2 ^ c.sh.nLog ≤ c.col.size := h25
  unfold InRange at *
  omega

/-- **A byte of the job.** -/
theorem AtTasks.job_byte (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) (hq : (c.env ext sv).J q) :
    (¬ scratchRet c.m c.S q ∨ c.fr.toNat + 80 ≤ q.toNat) ∧
      ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) ∧
      OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome := by
  have blk : ∀ {b}, b ∈ c.blocks ext sv → InRange b.1 b.2 q → _ := fun {b} hb hq ↦ by
    obtain ⟨h1, h2, h3⟩ := h.block hc hb hq
    exact (⟨.inl fun hs ↦ hc.stk_disp hs (rtMem_disp h3), hc.rt_pool h3, h1, h2⟩ :
      (¬ scratchRet c.m c.S q ∨ c.fr.toNat + 80 ≤ q.toNat) ∧
      ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) ∧
      OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome)
  have arg : ∀ {r}, r ∈ c.rs → InRange r.1 r.2 q → (c.m.dmem.get? q).isSome → _ := fun {r} hr hq hm ↦ by
    obtain ⟨h1, -, h3, -, h5⟩ := hc.reg hr hq
    have hn := hc.rs_disp hr hq hm
    exact (⟨.inl h1, h5, h.off hn h3, h.past.kept q (fun hx ↦ hn (rtMem_disp hx)) hm⟩ :
      (¬ scratchRet c.m c.S q ∨ c.fr.toNat + 80 ≤ q.toNat) ∧
      ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) ∧
      OffRt σ1 c.T c.sc.tbs c.sc.off c.sc.lines q ∧ (s.dmem.get? q).isSome)
  rcases hq with ⟨b, hb, hq⟩ | ⟨x, hx, hq⟩ | ⟨r, hr, hq⟩
  · simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    refine blk (Fn.ext_mem hw) ?_
    rwa [show (2560000 * c.w) = 8 * (25 * (12800 * c.w)) by omega]
  · rcases hc.ws_cases hx with ⟨o, v, -, h1, h2, rfl⟩ | ⟨g, hg, rfl | rfl⟩
    · replace hq : InRange (c.fr + BitVec.ofNat 64 o) 8 q := hq
      obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
      obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
      have ea : (c.fr + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = c.fr.toNat + o + j := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, f3 (by omega)]; omega
      have hs : scratchRet c.m c.S (c.fr + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
        (Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by rw [ea]; omega)
      have hn := hc.stk_disp hs
      have hm := hc.2.2.1.1.2.2
      obtain ⟨i, hi, e⟩ := Tramp.eq_add_of_inRange hs
      refine ⟨.inr (by rw [ea]; omega), fun hx ↦ (hc.reads hx).1 hs, h.off hn fun l hl i hi hx ↦ ?_,
        h.past.kept _ (fun hx ↦ hn (rtMem_disp hx)) (by rw [e]; exact hm i hi)⟩
      exact hc.2.2.1.2.2.2.2.2 l hl i hi (by rw [Tramp.inRange_one.mp hx]; exact hs)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
      refine blk (Fn.sv_mem hw) ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Tramp.Run.inRange_add (by omega)
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
      refine blk (Fn.sv_mem hw) ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Tramp.Run.inRange_add (by omega)
  · rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hq := hc.col_sub hq
      exact arg Fn.Pre.col_mem hq (LocalJob.mapped_at hc.col_mapped hq)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨t', ht', hq'⟩ := Fn.tab_byte ⟨t, ht, hq⟩
      exact arg (Fn.Pre.tab_mem ht') hq' (LocalJob.mapped_at (hc.tab_mapped ht') hq')

/-- The extent's bytes and an argument's are not the same. -/
theorem AtTasks.ext_arg (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (hw : 0 < c.w) {r : BitVec 64 × Nat} (hr : r ∈ c.rs)
    (hq : InRange r.1 r.2 q) (hm : (c.m.dmem.get? q).isSome) : ¬ InRange ext (2560000 * c.w) q := fun hx ↦
  hc.rs_disp hr hq hm (h.ext_mem hw hx)

/-- **What the trampoline's claims ask of the environment.** -/
theorem AtTasks.env_ok (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) {S1 S2 : Nat} (h1 : S2 + 1500 ≤ S1)
    (h2 : Keccak.linearStack ≤ S2) (h3 : 680 ≤ S2) : (c.env ext sv).Ok S1 S2 := by
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
  have hla := h.past.rt.1.2.1
  have he := (hla.2.2 _ (h.live ▸ List.mem_append_left _ (Fn.ext_mem hw))).2.1
  have hs := (hla.2.2 _ (h.live ▸ List.mem_append_left _ (Fn.sv_mem hw))).2.1
  have hcm := hc.col_le
  have hcn := hc.noWrap Fn.Pre.col_mem
  have h2n : 0 < 2 ^ c.sh.nLog := Nat.two_pow_pos _
  obtain ⟨h25, hle, h9⟩ : 25 * 2 ^ c.sh.nLog ≤ c.col.size ∧ c.inst ≤ 2 ^ c.sh.nLog ∧ 9 ≤ c.sh.nLog := by
    obtain ⟨-, -, -, -, -, -, hv, -, hle, -, hk, h25, -⟩ := hc
    exact ⟨h25, hle, hv.nLog_ge⟩
  unfold NoWrap at he hs hcn
  simp only at he hs hcn
  have fw : ∀ {o n : Nat}, o + n ≤ 232 → 0 < n → NoWrap (c.fr + BitVec.ofNat 64 o) n := fun {o n} ho hn ↦ by
    unfold NoWrap; rw [f3 (by omega)]; omega
  refine
    { big := h1, linStack := h2, lanesStack := h3, noWrap := fun q hq ↦ ?_, closure := fw (o := 88) (by decide) (by decide),
      slNoWrap := fw (o := 136) (by decide) (by decide), extNoWrap := ?_, lenLe := h25, blocks := ?_, colNoWrap := ?_, colExt := ?_,
      slotNoWrap := fun t ht ↦ ?_, tabExt := fun p hp hx ↦ ?_ }
  · rcases hc.ws_cases hq with ⟨o, v, -, h1, h2, rfl⟩ | ⟨g, hg, rfl | rfl⟩
    · exact fw (by omega) (by decide)
    · unfold NoWrap
      simp only
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · unfold NoWrap
      simp only
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · unfold NoWrap
    show ext.toNat + 8 * (25 * (12800 * c.w)) ≤ 2 ^ 64
    omega
  · have h2 : 2 ^ c.sh.nLog = 512 * 2 ^ (c.sh.nLog - 9) := by
      rw [show (512 : Nat) = 2 ^ 9 from rfl, ← Nat.pow_add]; congr 1; omega
    show 512 * ((c.inst + 511) / 512) ≤ 2 ^ c.sh.nLog
    omega
  · show (NativeRustcX64.reg c.m .r8).toNat + 200 * 2 ^ c.sh.nLog ≤ 2 ^ 64
    omega
  · refine Tramp.Run.apart_of_ne (show 0 < 200 * 2 ^ c.sh.nLog by omega) (show 0 < 8 * (25 * (12800 * c.w)) by omega) fun i hi j hj e ↦ ?_
    have hq := hc.col_sub (Tramp.Run.inRange_add hi)
    refine h.ext_arg hc hw Fn.Pre.col_mem hq (LocalJob.mapped_at hc.col_mapped hq) ?_
    have hj : InRange ext (8 * (25 * (12800 * c.w))) (ext + BitVec.ofNat 64 j) := Tramp.Run.inRange_add hj
    rw [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega] at hj
    exact e ▸ hj
  · have ht : t < c.w := ht
    show NoWrap (sv + BitVec.ofNat 64 (16 * t)) 16
    unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · obtain ⟨t, ht, hq⟩ := Fn.tab_byte hp
    refine h.ext_arg hc hw (Fn.Pre.tab_mem ht) hq (LocalJob.mapped_at (hc.tab_mapped ht) hq) ?_
    have hx : InRange ext (8 * (25 * (12800 * c.w))) p := hx
    rwa [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega] at hx

/-- **The job's invariant** in memory `d` that has the state's bytes but the return address's slot. -/
theorem AtTasks.env_inv (h : AtTasks c σ1 ext sv s) (hc : c.Pre) (h224 : 224 ≤ c.S) (hw : 0 < c.w) (hk : Kept s.dmem d)
    (hs : SameOutside s.dmem d (InRange c.fr 8)) : (c.env ext sv).Inv d := by
  obtain ⟨f1, f2, f3⟩ := hc.fr_nat h224
  have jb := fun {q} (hq : (c.env ext sv).J q) ↦ h.job_byte hc h224 hw hq
  have low : ∀ {q}, InRange c.fr 8 q → c.fr.toNat ≤ q.toNat ∧ q.toNat < c.fr.toNat + 8 := fun {q} hq ↦ by
    rwa [Sym.inRange_iff (by omega)] at hq
  have same : ∀ {q}, (c.env ext sv).J q → d.get? q = s.dmem.get? q := fun {q} hq ↦ hs q fun hx ↦ by
    have := low hx
    rcases (jb hq).1 with h1 | h1
    · exact h1 ((Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 (by omega))
    · omega
  have map : ∀ {q}, (c.env ext sv).J q → (d.get? q).isSome := fun hq ↦ hk _ (jb hq).2.2.2
  have wJ : ∀ {x}, x ∈ (c.env ext sv).ws → ∀ i < 8, (c.env ext sv).J (x.1 + BitVec.ofNat 64 i) := fun hx i hi ↦
    .inr (.inl ⟨_, hx, Tramp.Run.inRange_add hi⟩)
  refine ⟨⟨fun x hx ↦ ?_, fun r hr i hi ↦ map (.inr (.inr ⟨r, hr, Tramp.Run.inRange_add hi⟩)),
    fun b hb i hi ↦ map (.inl ⟨b, hb, Tramp.Run.inRange_add hi⟩), fun x hx b hb i hi hin ↦ ?_⟩, fun t ht ↦ ?_⟩
  · refine WordAt.of_agree ?_ fun i hi ↦ same (wJ hx i hi)
    rcases hc.ws_cases hx with ⟨o, v, hm, -, -, rfl⟩ | ⟨g, hg, rfl | rfl⟩
    · exact h.words (o, v) hm
    · exact (h.slots g hg).1
    · exact (h.slots g hg).2
  · simp only [FcEnv.bufs, List.mem_singleton] at hb
    subst hb
    have hin : InRange ext (2560000 * c.w) (x.1 + BitVec.ofNat 64 i) := by
      have hin : InRange ext (8 * (25 * (12800 * c.w))) (x.1 + BitVec.ofNat 64 i) := hin
      rwa [show 8 * (25 * (12800 * c.w)) = 2560000 * c.w by omega] at hin
    have slot : ∀ {a : Nat}, a + 8 ≤ 16 * c.w → ¬ InRange ext (2560000 * c.w) (sv + BitVec.ofNat 64 a + BitVec.ofNat 64 i) := fun {a} ha hx ↦ by
      refine live_not_both h.past.rt.1.2.1 (h.live ▸ List.mem_append_left _ (Fn.sv_mem hw)) (h.live ▸ List.mem_append_left _ (Fn.ext_mem hw))
        (fun e ↦ ?_) (q := sv + BitVec.ofNat 64 a + BitVec.ofNat 64 i) ?_ hx
      · have := congrArg Prod.snd e
        simp only at this
        omega
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Tramp.Run.inRange_add (by omega)
    rcases hc.ws_cases hx with ⟨o, v, -, h1, h2, rfl⟩ | ⟨g, hg, rfl | rfl⟩
    · refine hc.stk_disp ?_ (h.ext_mem hw hin)
      refine (Fn.stk_iff hc.2.2.1.1 h224).2.2.1.2 ?_
      simp only
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, f3 (by omega)]; omega
    · exact slot (by omega) hin
    · exact slot (by omega) hin
  · obtain ⟨h1, h2⟩ := rdTables_sub t ht
    obtain ⟨htab, hal⟩ : TablesAt c.m c.S fromCommittedTables ∧ ∀ a ∈ fcAligns, (addrOf a.1).toNat % a.2 = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htab, hal, -⟩ := hc
      exact ⟨htab, hal⟩
    obtain ⟨⟨b1, b2⟩, -, b4, -⟩ := htab _ h1
    refine ⟨fun i hi ↦ ?_, b4, ?_⟩
    · have hin : InRange (tableAddr t) t.2.1.length (tableAddr t + BitVec.ofNat 64 i) := Tramp.Run.inRange_add hi
      have hm := hc.tab_mapped h1 i hi
      refine (same (.inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), hin⟩))).trans (Eq.trans (h.past.same _ fun hx ↦ ?_) (b1 i hi))
      have hr := Fn.Pre.tab_mem (c := c) h1
      rcases hx with (hx | hx) | hx
      · exact (hc.reg hr hin).1 (by unfold scratch scratchRet InRange at *; omega)
      · exact hc.rs_disp hr hin hm hx
      · have hlen : 1 < t.2.1.length := by
          have : ∀ t ∈ fcRdTables, 1 < t.2.1.length := by decide +kernel
          exact this t ht
        exact not_both_of_apart (hc.itApart hr hlen) (hc.noWrap Fn.Pre.it_mem) (hc.noWrap hr) hx hin
    · rcases h2 with h2 | h2 | h2
      · rw [h2]; exact Nat.mod_one _
      · rw [h2]; exact b2
      · exact hal _ h2

end

end ProverAsm.Witness.X64.FromCommitted
