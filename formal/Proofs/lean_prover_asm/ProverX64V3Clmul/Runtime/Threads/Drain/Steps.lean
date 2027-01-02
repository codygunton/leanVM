module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Walks
public import ProverAsm.Runtime.X64.Drain.Steps
public import Elf.X64.Sym.WalkAcc
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Runtime.Threads.WalkLib
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import all ProverX64V3Clmul.Runtime.Threads.Drain.Walks

/-!
# The segments of `parallel::drain` between the counter's accesses (threads, step 1c)

`Runtime/X64/Drain/Steps.lean`'s runs again, on the walks of `Threads/Drain/Walks.lean`, which leave the counter and
the rest of the `Pool` out, as runs whose every step reads and writes only bytes of `Kd` and writes only the frame
(`Acc`): `drain`'s 88 bytes of stack, the job's words, `TOPOLOGY` and the trampoline's slot. So each segment is a
step of the thread model whatever the other threads write elsewhere (`Lift.stepAt_of_acc`). Each segment ends at a
counter access, a call of the trampoline or the return:

- `head_run`: from the entry to the counter's first load (20);
- `load_run`: from it (21) to the epilogue, or the first quotient (40) after a division (`div_quot`, `hop_run`);
- `first_run`: from the quotient to the first `lock xadd` (48), the range's size in RSI and RDX;
- `claim_run`: from it (49) to the epilogue, the counter at the task count, or to the call on the range from the
  `lock xadd`'s old value `v` to some `w` with `v < w ≤ n` (`Calls`), which returns to 57;
- `back_run`: from the load after a call (58 or 94) to the epilogue, or to a later quotient (77);
- `next_run`: from it to the later `lock xadd` (84); `claim2_run`: from it (85) as `claim_run`, back at 93;
- `leave_run`: the epilogue.

A range has `1` to `4096` tasks (`Batch`), whatever the counter held at its load: the proofs use only that, so the
value a load returns is free. With `n + 4096 ≤ 2 ^ 64` a claim's end does not wrap around.
-/

namespace ProverAsm.Threads.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (inRange_ofNat wordAt_of_write)
open ProverAsm.Runtime.DrainWalk (Geo Saves Out pushes framed sp_at ult64 eq64 add64 sub64 and64 or64 shl2 shr32
  small_of_or low32 load_word lt64 ofNat_toNat64 entry_zero div_at)

@[expose] public section

/-- The base of `drain`'s 88 bytes: 80 below the entry's RSP. -/
abbrev frame (x : MachineData) : BitVec 64 := rspOf x - 80#64

/-- The job's three words in the `Pool`. -/
abbrev jobAt (x : MachineData) : BitVec 64 := reg x .rdi + BitVec.ofNat 64 poolJob

/-- The counter's word. -/
abbrev ctrAt (x : MachineData) : BitVec 64 := reg x .rdi + BitVec.ofNat 64 poolCounter

/-- The trampoline's slot in the job's vtable. -/
abbrev slotAt (job : Job) : BitVec 64 := job.vtable + BitVec.ofNat 64 vtableCall

/-- **The bytes `drain` keeps to**, the counter left out: its frame and the return address, the job's words,
`TOPOLOGY` and the trampoline's slot. -/
def Kd [Host] (x : MachineData) (job : Job) (q : BitVec 64) : Prop :=
  InRange (frame x) 88 q ∨ InRange (jobAt x) 24 q ∨ InRange (addrOf topologyLabel) topoBytes q ∨
    InRange (slotAt job) 8 q

/-- A step of `drain`'s code within `Kd`, writing only its frame, from a place of the program. -/
abbrev Acc [Host] (x : MachineData) (job : Job) : MachineState → (MachineState → Prop) → Prop :=
  step1AccP (Kd x job) (InRange (frame x) 88)

/-- **At 20**, before the counter's first load: `TOPOLOGY`'s two counts in RAX and R12, the job in R13 to R15. -/
structure Hd (x : MachineData) (job : Job) (T : Nat) (u : MachineData) : Prop where
  rsp : rspOf u = rspOf x - 72#64
  rbx : reg u .rbx = reg x .rdi
  t4 : ((reg u .rax + reg u .r12) <<< 2).toNat = 4 * T
  r13 : reg u .r13 = job.vtable
  r14 : reg u .r14 = job.data
  r15 : (reg u .r15).toNat = job.tasks
  df : u.df = false
  saves : Saves x u.dmem

/-- **Between two accesses of the counter**: `drain`'s registers and its frame (`Runtime/X64/Drain/Steps.lean`'s `At`
without the counter). -/
structure At (x : MachineData) (job : Job) (T : Nat) (u : MachineData) : Prop where
  rsp : rspOf u = rspOf x - 72#64
  rbx : reg u .rbx = reg x .rdi
  r12 : (reg u .r12).toNat = 4 * T
  r14 : reg u .r14 = job.data
  r15 : (reg u .r15).toNat = job.tasks
  df : u.df = false
  saves : Saves x u.dmem

/-- **At a quotient**: it is not `0` if the rest is at least `4 T`. -/
def Quot (T : Nat) (u : MachineData) : Prop := 4 * T ≤ (reg u .rcx).toNat → 1 ≤ (reg u .rax).toNat

/-- **A range's size** `b`: `1` to `4096` tasks. -/
def Batch (b : BitVec 64) : Prop := 1 ≤ b.toNat ∧ b.toNat ≤ 4096

/-- **At the call of the trampoline** on the tasks from `v` to `w`, which returns to directive `r`
(`Runtime/X64/Drain/Steps.lean`'s `Calls` without the counter). -/
structure Calls [Host] (k : Nat) (x : MachineData) (job : Job) (T v w r : Nat) (st : MachineState) : Prop where
  pc : st.pc = job.entry
  ret : retOf st.data = Host.addrOf (k + r)
  rsp : rspOf st.data = rspOf x - 80#64
  rdi : reg st.data .rdi = job.data
  rsi : (reg st.data .rsi).toNat = v
  rdx : (reg st.data .rdx).toNat = w
  rbx : reg st.data .rbx = reg x .rdi
  r12 : (reg st.data .r12).toNat = 4 * T
  r13 : reg st.data .r13 = job.entry.toBitVec
  r14 : reg st.data .r14 = job.data
  r15 : (reg st.data .r15).toNat = job.tasks
  df : st.data.df = false
  saves : Saves x st.data.dmem
  lt : v < w
  le : w ≤ job.tasks

/-- Every write of `S` is in the first 8 bytes of region 0: a call's return address. -/
def wroteRet (S : SState) : Bool := S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 8)

/-- The walks' environment after the entry: the frame alone. -/
abbrev envL (x u : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine u [(frame x, 88)] (fun _ ↦ 0) ret

end

public section

/-! ## The environments -/

section
variable [Host] {x : MachineData} {job : Job}

theorem frame_in {i : Nat} (hi : i < 88) : Kd x job (frame x + BitVec.ofNat 64 i) := .inl (inRange_ofNat hi (by decide))

theorem envL_rd {u : MachineData} {ret : BitVec 64} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envL x u ret).regions[r]? = some (b, n) → ∀ i < n,
      Kd x job (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  match r, hb with
  | 0, hb => cases hb; exact frame_in hi
  | _ + 1, hb => simp at hb

omit [Host] in
theorem envL_wr {u : MachineData} {ret : BitVec 64} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envL x u ret).regions[r]? = some (b, n) →
      r ∉ (envL x u ret).roRegions → ∀ i < n, InRange (frame x) 88 (b + BitVec.ofNat 64 i) := by
  intro r b n hb _ i hi
  match r, hb with
  | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
  | _ + 1, hb => simp at hb

omit [Host] in
theorem envL_wf (g : Geo x) {u : MachineData} (hf : Mapped u.dmem (frame x) 88) (ret : BitVec 64) :
    (envL x u ret).WF :=
  Env.wf_of ⟨⟨hf, g.nw⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem envL_match {u : MachineData} (h : rspOf u = rspOf x - 72#64) (ret : BitVec 64) :
    Match (envL x u ret) tLoop u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨sp_at u h, trivial⟩ trivial trivial trivial

end

/-! ## The runs -/

section
variable [Host] {k : Nat} {x : MachineData} {job : Job} {T : Nat}

/-- **A walk on the frame alone**, from a state with RSP 72 below the entry's. -/
theorem frame_walk (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {cuts : List Nat} {i : Nat}
    {lv : List Leaf} (hw : run ParallelDrain.code ParallelDrain.jumpTargets cuts i tLoop = some lv)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (hsp : rspOf u.data = rspOf x - 72#64)
    (hpc : u.pc = Host.addrOf (k + i)) {ret : BitVec 64} (hret : AllOf (fun lf ↦ lf.stop.RetOk (envL x u.data ret) k) lv)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envL x u.data ret) k st → Eventually (Acc x job) Q st) lv) :
    Eventually (Acc x job) Q u :=
  walk_thenP hp hw (envL_wf g hf ret).toWFRo hret envL_rd envL_wr hpc (envL_match hsp ret) cont

/-- The registers a walk on the frame alone leaves as they were. -/
theorem keep_reg {u m : MachineData} {ret : BitVec 64} {S : SState} (hs : Match (envL x u ret) S m) {r : Reg64}
    (h : S.reg r = some (.reg r)) : reg m r = reg u r :=
  hs.regs r _ h

/-- **`div r`** (`step_divAcc`) from a place of the program. -/
theorem step_divP {Rd Wr : BitVec 64 → Prop} {env : Env} {S : SState} {m : MachineData} {w : Width}
    (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat} (hk : [divDir w r].IsInfixAt Host.prog k)
    (hpc : ProgPc (Host.addrOf k)) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1AccP Rd Wr)
      (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.of_imp (R₁ := Start.step1Pc { env with regions := [] } (fun a ↦ a = k))
    (fun s _ ⟨h1, a, h2, _, h4⟩ ↦ ⟨Kraken.Effects.AllAcc.mono
    (fun _ ⟨_, _, _, h, _⟩ => by simp at h) (fun _ ⟨_, _, _, h, _⟩ => by simp at h) h1,
      by rw [h2, h4]; exact hpc⟩) ?_
  apply Start.eventually_of_interpPc (env := { env with regions := [] }) (ok := fun a ↦ a = k) hk rfl
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (afterDiv i j S) { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (m.regs.get64 r)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (m.regs.get64 r)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Kraken.X64.Operation.interp, RegOrMem.interp,
      Kraken.Effects.AllAcc, get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
  all_goals first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod]

/-- **A division by R12** of `4 T`, the dividend the rest RCX: the quotient is not `0` if the rest is at least `4 T`,
and no register but RAX and RDX changes. -/
theorem div_quot (hp : NativeRustcX64.Placed ParallelDrain.code k) {Rd Wr : BitVec 64 → Prop} {w : Width}
    (hw : w = .W32 ∨ w = .W64) {j : Nat} (hj : ParallelDrain.code[j]? = some (divDir w .r12)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hdx : reg st.data .rdx = 0) (h12 : (reg st.data .r12).toNat = 4 * T)
    (hT : 0 < 4 * T) (hax : (low w (reg st.data .rax)).toNat = (reg st.data .rcx).toNat)
    (h32 : w = .W32 → 4 * T < 2 ^ 32) :
    Eventually (step1AccP Rd Wr) (fun st' ↦ st'.pc = Host.addrOf (k + (j + 1)) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      (∀ g, g ≠ .rax → g ≠ .rdx → reg st'.data g = reg st.data g) ∧ Quot T st'.data) st := by
  obtain ⟨m, pc⟩ := st
  dsimp only at hpc hdx h12 hax ⊢
  subst hpc
  have hl12 : (low w (reg m .r12)).toNat = 4 * T := by
    rcases hw with rfl | rfl
    · exact (low32 (by rw [h12]; exact h32 rfl)).trans h12
    · rw [low_W64]; exact h12
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then udivW w (reg m .rax) (reg m .r12) else umodW w (reg m .rax) (reg m .r12)
  have hm : Match (Env.ofMachine m [] vars) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have hd : low w (m.regs.get64 .rdx) = 0 := by
    rw [show m.regs.get64 .rdx = 0 from hdx]
    rcases hw with rfl | rfl <;> rfl
  have hb : low w (m.regs.get64 .r12) ≠ 0 := fun e ↦ by
    have : (low w (reg m .r12)).toNat = 0 := by rw [show reg m .r12 = m.regs.get64 .r12 from rfl, e]; rfl
    omega
  refine (step_divP (Rd := Rd) (Wr := Wr) hw (Cfg.placed_infix hp hj)
    (progPc_of hp (List.getElem?_eq_some_iff.mp hj).1) hm hd hb (i := 0) (j := 1) rfl rfl).monoR
    fun st' ⟨h1, h2⟩ ↦ ⟨h1, h2.dmem_eq (Env.wf_of trivial List.Pairwise.nil) rfl, h2.df, fun g h3 h4 ↦ ?_, fun h ↦ ?_⟩
  · exact h2.regs g (.reg g) (by cases g <;> first | rfl | exact absurd rfl h3 | exact absurd rfl h4)
  · have ercx : reg st'.data .rcx = reg m .rcx := h2.regs .rcx (.reg .rcx) rfl
    have erax : reg st'.data .rax = udivW w (reg m .rax) (reg m .r12) := h2.regs .rax _ rfl
    rw [ercx] at h
    rw [erax, udivW, hax, hl12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (reg m .rcx).isLt)]
    exact (Nat.one_le_div_iff hT).mpr h

/-- **From a 64-bit division to the code after the 32-bit one**, the state as it was. -/
theorem hop_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {j l : Nat}
    (hw : run ParallelDrain.code ParallelDrain.jumpTargets [l] j tLoop = some [⟨[], tLoop, .at l⟩]) {u : MachineState}
    (hf : Mapped u.data.dmem (frame x) 88) (hsp : rspOf u.data = rspOf x - 72#64) (hpc : u.pc = Host.addrOf (k + j)) :
    Eventually (Acc x job) (fun st ↦ st.pc = Host.addrOf (k + l) ∧ st.data.dmem = u.data.dmem ∧
      st.data.df = u.data.df ∧ ∀ r, reg st.data r = reg u.data r) u :=
  frame_walk (ret := 0) hp g hw hf hsp hpc ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq⟩ ↦ .done _
    ⟨hq, hs.dmem_eq (envL_wf g hf 0) rfl, hs.df, fun r ↦ by
      by_cases hr : r = .rsp
      · subst hr; exact (hs.regs .rsp _ rfl).trans (sp_at u.data hsp).symm
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr)⟩, trivial⟩

omit [Host] in
/-- `At` and `Quot` after a division and its hop, from the state before the division. -/
theorem at_of_div {u st : MachineData} (h : At x job T u) (hm : st.dmem = u.dmem) (hdf : st.df = u.df)
    (hr : ∀ g, g ≠ .rax → g ≠ .rdx → reg st g = reg u g) : At x job T st :=
  ⟨(hr .rsp (by decide) (by decide)).trans h.rsp, (hr .rbx (by decide) (by decide)).trans h.rbx, by
    rw [hr .r12 (by decide) (by decide)]; exact h.r12, (hr .r14 (by decide) (by decide)).trans h.r14, by
    rw [hr .r15 (by decide) (by decide)]; exact h.r15, hdf.trans h.df, by rw [hm]; exact h.saves⟩

/-- **A division, then the hop to the quotient's use** (`l`), from a leaf at the 64-bit (`j64`) or 32-bit (`j32`)
division. -/
theorem div_to (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {w : Width} (hw : w = .W32 ∨ w = .W64)
    {j l : Nat} (hj : ParallelDrain.code[j]? = some (divDir w .r12))
    (hop : w = .W64 → run ParallelDrain.code ParallelDrain.jumpTargets [l] (j + 1) tLoop = some [⟨[], tLoop, .at l⟩])
    (hl : w = .W32 → j + 1 = l) {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hf : Mapped st.data.dmem (frame x) 88)
    (h : At x job T st.data) (hT : 0 < 4 * T) (hdx : reg st.data .rdx = 0)
    (hax : (low w (reg st.data .rax)).toNat = (reg st.data .rcx).toNat) (h32 : w = .W32 → 4 * T < 2 ^ 32) :
    Eventually (Acc x job) (fun st' ↦ st'.pc = Host.addrOf (k + l) ∧ st'.data.dmem = st.data.dmem ∧
      At x job T st'.data ∧ (∀ g, g ≠ .rax → g ≠ .rdx → reg st'.data g = reg st.data g) ∧ Quot T st'.data) st := by
  refine eventually_trans _ _ _ _ (div_quot hp hw hj hpc hdx h.r12 hT hax h32) fun s ⟨p1, p2, p3, p4, p5⟩ ↦ ?_
  have a := at_of_div h p2 p3 p4
  rcases hw with rfl | rfl
  · exact .done _ ⟨by rw [← hl rfl]; exact p1, p2, a, p4, p5⟩
  · refine (hop_run hp g (hop rfl) (by rw [p2]; exact hf) a.rsp p1).monoR fun s' ⟨q1, q2, q3, q4⟩ ↦
      ⟨q1, q2.trans p2, at_of_div a q2 q3 fun r _ _ ↦ q4 r, fun r h1 h2 ↦ (q4 r).trans (p4 r h1 h2), ?_⟩
    intro hq
    rw [q4 .rcx] at hq
    rw [q4 .rax]
    exact p5 hq

/-- The environment of the walk from the entry: the frame, the job's words at `J` and `TOPOLOGY` (read only). -/
abbrev envH (x : MachineData) (J : BitVec 64) : Env :=
  { Env.ofMachine x [(frame x, 88), (J, 24), (addrOf topologyLabel, topoBytes)] with roRegions := [1, 2] }

omit [Host] in
/-- The job's three words are data memory. -/
theorem job_mapped {p : BitVec 64} {d : DataMem} {a b c : Nat} (h1 : WordAt d (p + BitVec.ofNat 64 poolJob) 8 a)
    (h2 : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 b) (h3 : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 c) :
    Mapped d (p + BitVec.ofNat 64 poolJob) 24 := by
  intro i hi
  by_cases h8 : i < 8
  · exact h1.1 i h8
  have e : ∀ o, o ≤ i → p + BitVec.ofNat 64 poolJob + BitVec.ofNat 64 i =
      p + BitVec.ofNat 64 (poolJob + o) + BitVec.ofNat 64 (i - o) := fun o ho ↦ by
    rw [addr_add, addr_add, show poolJob + o + (i - o) = poolJob + i by omega]
  by_cases h16 : i < 16
  · rw [e 8 (by omega)]; exact h2.1 _ (by omega)
  · rw [e 16 (by omega)]; exact h3.1 _ (by omega)

/-- **From the entry to the counter's first load** (20). It writes only the 80 bytes below the return address. -/
theorem head_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hf : Mapped x.dmem (frame x) 88)
    (htop : TopologyAt T x.dmem) (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false) (hT4 : 4 * T < 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (ha : Apart (frame x) 88 (addrOf topologyLabel) topoBytes) :
    Eventually (Acc x job) (fun st ↦ st.pc = Host.addrOf (k + 20) ∧ Hd x job T st.data ∧
      SameOutside x.dmem st.data.dmem (InRange (frame x) 80) ∧ Kept x.dmem st.data.dmem)
      ⟨x, Kraken.label! drainLabel⟩ := by
  obtain ⟨pf, ef, t1, t2, t3, t4, t5⟩ := htop
  obtain ⟨hj0, hj1, hj2, hj3, -⟩ := hjob
  have hnw : (frame x).toNat + 88 ≤ 2 ^ 64 := g.nw
  have hpw : (reg x .rdi).toNat + 640 ≤ 2 ^ 64 := g.pool
  have hap : Apart (frame x) 88 (reg x .rdi) 640 := g.apart
  unfold Apart at hap
  have ej : (jobAt x).toNat = (reg x .rdi).toNat + 512 := by unfold jobAt poolJob; bv_omega
  have hjm : Mapped x.dmem (jobAt x) 24 := job_mapped hj1 hj2 hj3
  have w0 : WordAt x.dmem (jobAt x + BitVec.ofNat 64 0) 8 job.data.toNat := by rw [BitVec.add_zero]; exact hj1
  have w8 : WordAt x.dmem (jobAt x + BitVec.ofNat 64 8) 8 job.vtable.toNat := by
    show WordAt x.dmem (reg x .rdi + BitVec.ofNat 64 poolJob + BitVec.ofNat 64 8) 8 _
    rw [addr_add]; exact hj2
  have w16 : WordAt x.dmem (jobAt x + BitVec.ofNat 64 16) 8 job.tasks := by
    show WordAt x.dmem (reg x .rdi + BitVec.ofNat 64 poolJob + BitVec.ofNat 64 16) 8 _
    rw [addr_add]; exact hj3
  have hrdi : reg x .rdi = jobAt x + BitVec.ofInt 64 (-512) := by
    show reg x .rdi = reg x .rdi + BitVec.ofNat 64 poolJob + BitVec.ofInt 64 (-512)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 poolJob + BitVec.ofInt 64 (-512) = 0#64 by decide, BitVec.add_zero]
  generalize hJ : jobAt x = J at ej hjm w0 w8 w16 hrdi
  let env := envH x J
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hf, hnw⟩, ⟨hjm, by show J.toNat + 24 ≤ 2 ^ 64; omega⟩, ⟨fun i hi ↦ ?_, htn⟩, trivial⟩ ?_
    · unfold topoBytes at hi
      show (x.dmem.get? _).isSome
      by_cases h8 : i < 8
      · exact t1.1 i h8
      by_cases h16 : i < 16
      · have := t2.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (i - 8) = i by omega] at this
      · have := t3.1 (i - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, show 16 + (i - 16) = i by omega] at this
    · intro r r' b b' n n' hro hne h1 h2
      match r, r', h1, h2 with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, h1, h2 => cases h1; cases h2; unfold Apart; omega
      | 0, 2, h1, h2 => cases h1; cases h2; exact ha
      | 0, _ + 3, _, h2 => nomatch h2
      | 1, _, _, _ => exact (hro (show 1 ∈ [1, 2] by decide)).elim
      | 2, _, _, _ => exact (hro (show 2 ∈ [1, 2] by decide)).elim
      | _ + 3, _, h1, _ => nomatch h1
  have hm : Match env tHead x := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, hrdi, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf x = rspOf x - 80#64 + BitVec.ofInt 64 80
    rw [show BitVec.ofInt 64 80 = 80#64 by decide, BitVec.sub_add_cancel]
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Kd x job (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb => cases hb; exact frame_in hi
    | 1, hb => cases hb; exact .inr (.inl (by rw [← hJ]; exact inRange_ofNat hi (by decide)))
    | 2, hb => cases hb; exact .inr (.inr (.inl (inRange_ofNat hi (by decide))))
    | _ + 3, hb => simp [env] at hb
  have hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      InRange (frame x) 88 (b + BitVec.ofNat 64 i) := by
    intro r b n hb hro i hi
    match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact (hro (show 1 ∈ [1, 2] by decide)).elim
    | 2, _ => exact (hro (show 2 ∈ [1, 2] by decide)).elim
    | _ + 3, hb => simp [env] at hb
  -- The words that the code reads.
  have hn := lt64 hj3
  have ld : env.load 1 0 8 = job.data := (load_word (env := env) (r := 1) (o := 0) w0).trans (ofNat_toNat64 _)
  have lv : env.load 1 8 8 = job.vtable := (load_word (env := env) (r := 1) (o := 8) w8).trans (ofNat_toNat64 _)
  have ln : env.load 1 16 8 = BitVec.ofNat 64 job.tasks := load_word (env := env) (r := 1) (o := 16) w16
  have l0 : env.load 2 0 8 = BitVec.ofNat 64 pf := load_word (env := env) (by
    show WordAt x.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 pf
    rw [BitVec.add_zero]; exact t1)
  have l8 : env.load 2 8 8 = BitVec.ofNat 64 ef := load_word (env := env) t2
  have l16 : env.load 2 16 4 = BitVec.ofNat 64 0 := load_word (env := env) t3
  have hr12 : ((BitVec.ofNat 64 pf + BitVec.ofNat 64 ef) <<< 2).toNat = 4 * T := by
    have := lt64 t1
    have := lt64 t2
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have mem : ∀ (S : SState) (st : MachineState), Match env S st.data → framed S = true →
      SameOutside x.dmem st.data.dmem (InRange (frame x) 80) ∧ Kept x.dmem st.data.dmem := fun S st hs h1 ↦
    ⟨fun q hq ↦ hs.sameOutside_ro hwf q fun ⟨w, hw, b, sz, hb', hlo, hhi⟩ ↦ hq (by
      have hw' := List.all_eq_true.mp h1 w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
      rw [hw'.1] at hb'
      cases hb'
      rw [inRange_iff (by omega)]
      omega), hs.kept_ro hwf⟩
  have hb0 : (frame x).toNat = (rspOf x).toNat - 80 := g.base
  have sv : ∀ (S : SState) (st : MachineState), Match env S st.data → framed S = true → pushes S →
      Saves x st.data.dmem := by
    intro S st hs h1 h2
    have w : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 88 → (∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg r, i)) →
        WordAt st.data.dmem (frame x + BitVec.ofNat 64 o) 8 (reg x r).toNat := fun h3 h4 ↦
      wordAt_of_write hs (r := 0) rfl h3 h4 (Nat.mod_eq_of_lt (BitVec.isLt _))
    refine ⟨w (by decide) fun i hi ↦ (h2 i hi).1, w (by decide) fun i hi ↦ (h2 i hi).2.1,
      w (by decide) fun i hi ↦ (h2 i hi).2.2.1, w (by decide) fun i hi ↦ (h2 i hi).2.2.2.1,
      w (by decide) fun i hi ↦ (h2 i hi).2.2.2.2.1, w (by decide) fun i hi ↦ (h2 i hi).2.2.2.2.2, fun i hi ↦
        (mem S st hs h1).1 _ fun h ↦ ?_⟩
    have := g.low
    have := g.top
    rw [inRange_iff (by omega)] at h
    have e : (rspOf x + BitVec.ofNat 64 i).toNat = (rspOf x).toNat + i := by bv_omega
    omega
  have hpc0 : (⟨x, Kraken.label! drainLabel⟩ : MachineState).pc = Host.addrOf (k + 0) := by
    show Kraken.label! drainLabel = _
    rw [show drainLabel = ParallelDrain.entryLabel from rfl, hp.label ParallelDrain.entry_at, entry_zero]
  refine walk_thenP hp headT hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr hpc0 hm
    ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, _, hq⟩ ↦ ?_, trivial⟩
  · have h1 := hc.1
    simp only [SBool.eval, Sym.eval, eq64, and64, ld, BitVec.and_self, decide_eq_true_eq] at h1
    exact absurd h1 hj0
  · have h1 := hc.1
    simp only [SBool.eval, Sym.eval, l16] at h1
    exact absurd h1 (by decide)
  · obtain ⟨m1, m2⟩ := mem _ st hs (by decide +kernel)
    refine .done _ ⟨hq, ⟨(hs.regs .rsp _ rfl).trans ?_, (hs.regs .rbx _ rfl).trans ?_, ?_, (hs.regs .r13 _ rfl).trans lv,
      (hs.regs .r14 _ rfl).trans ld, ?_, hs.df.trans hdf, sv _ st hs (by decide +kernel) (by decide +kernel)⟩, m1, m2⟩
    · show rspOf x - 80#64 + BitVec.ofInt 64 8 = _
      rw [show BitVec.ofInt 64 8 = 8#64 by decide]
      bv_omega
    · exact hrdi.symm
    · rw [show reg st.data .rax = _ from hs.regs .rax _ rfl, show reg st.data .r12 = _ from hs.regs .r12 _ rfl]
      simp only [Sym.eval, l0, l8]
      exact hr12
    · rw [show reg st.data .r15 = _ from hs.regs .r15 _ rfl]
      simp only [Sym.eval, ln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **From the counter's first load** (21) to the epilogue, if the loaded value is past the task count, or to the first
quotient (40). Whatever the load returned: the rest is from it, and the range's size only needs the quotient's `Quot`. -/
theorem load_run_done (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : Hd x job T u.data) (hpc : u.pc = Host.addrOf (k + 21)) :
    Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧
      ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data ∧ job.tasks ≤ (reg u.data .rdx).toNat) ∨
      st.pc = Host.addrOf (k + 40) ∧ At x job T st.data ∧ reg st.data .r13 = job.vtable ∧ Quot T st.data)) u := by
  have hwf := envL_wf g hf 0
  have h4 : 0 < 4 * T := by omega
  obtain ⟨dv, dl, -, -⟩ := div_at
  -- The state at a division, from a leaf.
  have atd : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rbx) →
      S.reg .r12 = some (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.reg .r12)) (.lit 2)) →
      S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) → At x job T st.data := by
    intro S st hs h1 h2 h3 h4 h5 h6
    have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf h1
    refine ⟨(hs.regs .rsp _ h2).trans ((sp_at u.data h.rsp).symm.trans h.rsp), (hs.regs .rbx _ h3).trans h.rbx, ?_,
      (hs.regs .r14 _ h5).trans h.r14, by rw [show reg st.data .r15 = reg u.data .r15 from hs.regs .r15 _ h6]; exact h.r15,
      hs.df.trans h.df, by rw [hd]; exact h.saves⟩
    rw [show reg st.data .r12 = _ from hs.regs .r12 _ h4]
    simp only [Sym.eval, add64]
    rw [shl2]
    exact h.t4
  refine frame_walk (ret := 0) hp g loadT hf h.rsp hpc ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, trivial⟩
  · refine .done _ ⟨hs.dmem_eq hwf rfl, .inl ⟨hq, ⟨(hs.regs .rsp _ rfl).trans ((sp_at u.data h.rsp).symm.trans h.rsp),
      hs.df.trans h.df, by rw [hs.dmem_eq hwf rfl]; exact h.saves⟩, ?_⟩⟩
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, ult64] at h1
    rw [← h.r15]
    simpa using h1
  · have h1 := hc.1
    simp only [SBool.eval, Sym.eval, eq64, and64, add64, decide_eq_true_eq] at h1
    rw [shl2, BitVec.and_self] at h1
    have e : (reg u.data .rax + reg u.data .r12) <<< 2 = 0#64 := h1
    have := h.t4
    rw [e] at this
    simp at this
    omega
  · -- The 32-bit division.
    have hs1 := hc.1
    simp only [SBool.eval, Sym.eval, eq64, sub64, or64, add64, decide_eq_true_eq] at hs1
    rw [shr32, shl2] at hs1
    obtain ⟨s1, s2⟩ := small_of_or hs1
    have s1' : (reg u.data .r15 - reg u.data .rdx).toNat < 2 ^ 32 := s1
    have s2' : ((reg u.data .rax + reg u.data .r12) <<< 2).toNat < 2 ^ 32 := s2
    have e2 : ((reg u.data .rax + reg u.data .r12) <<< 2).toNat = 4 * T := h.t4
    have a := atd _ st hs rfl rfl rfl rfl rfl rfl
    have ecx : reg st.data .rcx = reg u.data .r15 - reg u.data .rdx := hs.regs .rcx _ rfl
    have eax : reg st.data .rax = ext .W32 (low .W32 (reg u.data .r15 - reg u.data .rdx)) := hs.regs .rax _ rfl
    have e : (ext .W32 (low .W32 (reg u.data .r15 - reg u.data .rdx))).toNat = (reg u.data .r15 - reg u.data .rdx).toNat := by
      simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
      omega
    refine (div_to hp g (.inl rfl) dl (fun h ↦ by cases h) (fun _ ↦ rfl) hq (by rw [hs.dmem_eq hwf rfl]; exact hf) a h4
      (hs.regs .rdx _ rfl) ?_ fun _ ↦ by rw [e2] at s2'; exact s2').monoR fun s ⟨p1, p2, p3, p4, p5⟩ ↦
        ⟨p2.trans (hs.dmem_eq hwf rfl), .inr ⟨p1, p3, (p4 .r13 (by decide) (by decide)).trans ((hs.regs .r13 _ rfl).trans h.r13),
          p5⟩⟩
    rw [eax, ecx, low32 (by rw [e]; exact s1'), e]
  · -- The 64-bit division.
    have a := atd _ st hs rfl rfl rfl rfl rfl rfl
    have ecx : reg st.data .rcx = reg u.data .r15 - reg u.data .rdx := hs.regs .rcx _ rfl
    have eax : reg st.data .rax = reg u.data .r15 - reg u.data .rdx := hs.regs .rax _ rfl
    refine (div_to hp g (.inr rfl) dv (fun _ ↦ hop1_eq) (fun h ↦ by cases h) hq
      (by rw [hs.dmem_eq hwf rfl]; exact hf) a h4 (hs.regs .rdx _ rfl) (by rw [low_W64, eax, ecx])
      fun h ↦ by cases h).monoR fun s ⟨p1, p2, p3, p4, p5⟩ ↦
        ⟨p2.trans (hs.dmem_eq hwf rfl), .inr ⟨p1, p3,
          (p4 .r13 (by decide) (by decide)).trans ((hs.regs .r13 _ rfl).trans h.r13), p5⟩⟩

/-- `load_run_done`, without the reason of the end. -/
theorem load_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : Hd x job T u.data) (hpc : u.pc = Host.addrOf (k + 21)) :
    Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧ ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data) ∨
      st.pc = Host.addrOf (k + 40) ∧ At x job T st.data ∧ reg st.data .r13 = job.vtable ∧ Quot T st.data)) u :=
  (load_run_done hp g hT hT4 hf h hpc).monoR fun _ h ↦ h.imp_right (.imp_left (.imp_right And.left))

/-- **From the first quotient to the first `lock xadd`** (48): the range's size in RSI and RDX. -/
theorem first_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {u : MachineState}
    (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data) (hq : Quot T u.data)
    (hpc : u.pc = Host.addrOf (k + 40)) :
    Eventually (Acc x job) (fun st ↦ st.pc = Host.addrOf (k + 48) ∧ st.data.dmem = u.data.dmem ∧ At x job T st.data ∧
      reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rdx = reg st.data .rsi ∧ Batch (reg st.data .rsi)) u := by
  have hwf := envL_wf g hf 0
  refine frame_walk (ret := 0) hp g firstT hf h.rsp hpc ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq'⟩ ↦ .done _ ?_, trivial⟩
  have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf rfl
  refine ⟨hq', hd, ⟨(hs.regs .rsp _ rfl).trans ((sp_at u.data h.rsp).symm.trans h.rsp), (hs.regs .rbx _ rfl).trans h.rbx,
    by rw [keep_reg hs rfl]; exact h.r12, (hs.regs .r14 _ rfl).trans h.r14, by rw [keep_reg hs rfl]; exact h.r15,
    hs.df.trans h.df, by rw [hd]; exact h.saves⟩, keep_reg hs rfl,
    (hs.regs .rdx _ rfl).trans (hs.regs .rsi _ rfl).symm, ?_⟩
  rw [show reg st.data .rsi = _ from hs.regs .rsi _ rfl]
  have hr12 : ((envL x u.data 0).regs .r12).toNat = 4 * T := h.r12
  have pos : 4 * T ≤ ((envL x u.data 0).regs .rcx).toNat → 1 ≤ ((envL x u.data 0).regs .rax).toNat := hq
  simp only [Batch, Sym.eval, SBool.eval, ult64, eq64, hr12, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  split
  · rename_i hc
    have := pos (by simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; omega)
    split
    · rename_i hc'
      simp only [decide_eq_true_eq] at hc'
      omega
    · decide
  · decide

/-- The environment of the walk after the first `lock xadd`: the frame, and the trampoline's slot (read only). -/
abbrev envF (x : MachineData) (job : Job) (u : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine u [(frame x, 88), (slotAt job, 8)] (fun _ ↦ 0) ret with roRegions := [1] }

/-- What a leaf that writes only the call's return address leaves of the memory. -/
theorem wrote_ret (g : Geo x) {env : Env} (hwf : env.WFRo) {S : SState} {m : MachineData} (hm : Match env S m)
    (h0 : env.regions[0]? = some (frame x, 88)) (hS : wroteRet S = true) :
    SameOutside env.mem0 m.dmem (InRange (frame x) 8) ∧ Kept env.mem0 m.dmem := by
  refine ⟨fun q hq ↦ hm.sameOutside_ro hwf q fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ hq ?_, hm.kept_ro hwf⟩
  have hw' := List.all_eq_true.mp hS w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rw [hw'.1, h0] at hb
  cases hb
  have hnw : (frame x).toNat + 88 ≤ 2 ^ 64 := g.nw
  rw [inRange_iff (by omega)]
  omega

/-- **At the call**, from a claiming walk's leaf: the range from `v`, the `lock xadd`'s old value in RSI, of size
`b` (`Batch`), cut at the task count. -/
theorem calls_of (g : Geo x) {env : Env} (hwf : env.WFRo) {u : MachineData} (h : At x job T u)
    (hr : ∀ r, env.regs r = reg u r) (hd : env.mem0 = u.dmem) (hdf : env.df = u.df)
    (h0 : env.regions[0]? = some (frame x, 88)) (hroom : job.tasks + 4096 ≤ 2 ^ 64) {bS : Sym}
    (hb : Batch (bS.eval env)) (hvn : (reg u .rsi).toNat < job.tasks) {S : SState} {st : MachineState}
    (hs : Match env S st.data) (hS : wroteRet S = true) (e1 : S.reg .rsp = some (.ptr 0 0))
    (e2 : S.reg .rbx = some (.reg .rbx)) (e3 : S.reg .r12 = some (.reg .r12)) (e4 : S.reg .r14 = some (.reg .r14))
    (e5 : S.reg .r15 = some (.reg .r15)) (e6 : S.reg .rdi = some (.reg .r14)) (e7 : S.reg .rsi = some (.reg .rsi))
    (e8 : S.reg .rdx = some (.ite (.cmp .ult .W64 (.reg .r15) (.bin .add .W64 (.reg .rsi) bS)) (.reg .r15)
      (.bin .add .W64 (.reg .rsi) bS))) {t s13 : Sym}
    (e9 : S.reg .r13 = some s13) (h13 : s13.eval env = job.entry.toBitVec) (ht : t.eval env = job.entry.toBitVec)
    {j : Nat} (hq : Stop.Ok env k st (.callAt t j)) :
    Calls k x job T (reg u .rsi).toNat (reg st.data .rdx).toNat j st ∧
      (reg st.data .rdx).toNat = min job.tasks ((reg u .rsi).toNat + (bS.eval env).toNat) ∧
      SameOutside u.dmem st.data.dmem (InRange (frame x) 8) ∧ Kept u.dmem st.data.dmem := by
  have b0 : env.base 0 = frame x := by unfold Env.base; rw [h0]; rfl
  obtain ⟨hso, hk⟩ := wrote_ret g hwf hs h0 hS
  rw [hd] at hso hk
  have z0 : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ by
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hv := hvn
  have hb1 := hb.1
  have hb2 := hb.2
  have hsum : ((reg u .rsi) + bS.eval env).toNat = (reg u .rsi).toNat + (bS.eval env).toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hr15 : (env.regs .r15).toNat = job.tasks := by rw [hr]; exact h.r15
  have erdx : (reg st.data .rdx).toNat = min job.tasks ((reg u .rsi).toNat + (bS.eval env).toNat) := by
    rw [show reg st.data .rdx = _ from hs.regs .rdx _ e8]
    simp only [Sym.eval, SBool.eval, ult64, add64, hr]
    rw [hsum, h.r15]
    split <;> rename_i hc
    · have hc' : job.tasks < (reg u .rsi).toNat + (bS.eval env).toNat := by simpa using hc
      rw [h.r15]; omega
    · have hc' : ¬ job.tasks < (reg u .rsi).toNat + (bS.eval env).toNat := by simpa using hc
      rw [hsum]; omega
  have hsv : Saves x st.data.dmem := h.saves.of_agree fun i h1 h2 ↦ hso _ fun hq ↦ by
    have hnw : (frame x).toNat + 88 ≤ 2 ^ 64 := g.nw
    have hq' : InRange (frame x) 8 (frame x + BitVec.ofNat 64 i) := hq
    rw [inRange_iff (by omega)] at hq'
    have e : (frame x + BitVec.ofNat 64 i).toNat = (frame x).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨⟨by rw [hq.1, ht, Int64.ofBitVec_toBitVec], hq.2, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    hs.df.trans (hdf.trans h.df), hsv, ?_, ?_⟩, ?_, hso, hk⟩
  · exact (hs.regs .rsp _ e1).trans (by simp only [Sym.eval, b0, z0])
  · exact (hs.regs .rdi _ e6).trans ((hr .r14).trans h.r14)
  · rw [show reg st.data .rsi = _ from hs.regs .rsi _ e7]
    show (env.regs .rsi).toNat = _
    rw [hr]
  · exact (hs.regs .rbx _ e2).trans ((hr .rbx).trans h.rbx)
  · rw [show reg st.data .r12 = _ from hs.regs .r12 _ e3]
    show (env.regs .r12).toNat = _
    rw [hr]; exact h.r12
  · exact (hs.regs .r13 _ e9).trans h13
  · exact (hs.regs .r14 _ e4).trans ((hr .r14).trans h.r14)
  · rw [show reg st.data .r15 = _ from hs.regs .r15 _ e5]
    exact hr15
  · rw [erdx]; omega
  · rw [erdx]; omega
  · exact erdx

/-- **From the first `lock xadd`** (49), its old value `v` in RSI and the range's size in RDX: to the epilogue if `v`
is past the task count, else to the call of the trampoline on the range from `v`, which returns to 57. It writes only
the call's return address. -/
theorem claim_run_min (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data) (h13 : reg u.data .r13 = job.vtable)
    (hb : Batch (reg u.data .rdx)) (hsl : VtableSlotAt u.data.dmem job.vtable vtableCall job.entry)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hpc : u.pc = Host.addrOf (k + 49)) :
    Eventually (Acc x job) (fun st ↦ (st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ (reg u.data .rsi).toNat ∧
      st.data.dmem = u.data.dmem ∧ Out x st.data) ∨
      Calls k x job T (reg u.data .rsi).toNat (reg st.data .rdx).toNat 57 st ∧
        (reg st.data .rdx).toNat = min job.tasks ((reg u.data .rsi).toNat + (reg u.data .rdx).toNat) ∧
        SameOutside u.data.dmem st.data.dmem (InRange (frame x) 8) ∧ Kept u.data.dmem st.data.dmem) u := by
  let env := envF x job u.data (Host.addrOf (k + 57)).toBitVec
  have hvw : NoWrap (slotAt job) 8 := by
    have := hsl.2
    unfold NoWrap slotAt vtableCall at *
    bv_omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hf, g.nw⟩, ⟨hsl.1.1, hvw⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    match r, r', h1, h2 with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, h1, h2 => cases h1; cases h2; exact ha
    | 0, _ + 2, _, h2 => nomatch h2
    | 1, _, _, _ => exact (hro (show 1 ∈ [1] by decide)).elim
    | _ + 2, _, h1, _ => nomatch h1
  have hm : Match env tFirst u.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨sp_at u.data h.rsp, ?_, trivial⟩ trivial trivial trivial
    show reg u.data .r13 = job.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [h13, show BitVec.ofInt 64 (-40) = -40#64 by decide, show BitVec.ofNat 64 vtableCall = 40#64 from rfl]
    bv_omega
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Kd x job (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb => cases hb; exact frame_in hi
    | 1, hb => cases hb; exact .inr (.inr (.inr (inRange_ofNat hi (by decide))))
    | _ + 2, hb => simp [env] at hb
  have hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      InRange (frame x) 88 (b + BitVec.ofNat 64 i) := by
    intro r b n hb hro i hi
    match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact (hro (show 1 ∈ [1] by decide)).elim
    | _ + 2, hb => simp [env] at hb
  have hle : env.load 1 0 8 = job.entry.toBitVec := by
    have w0 : WordAt u.data.dmem (slotAt job + BitVec.ofNat 64 0) 8 job.entry.toBitVec.toNat := by
      rw [BitVec.add_zero]; exact hsl.1
    exact (load_word (env := env) (r := 1) (o := 0) w0).trans (ofNat_toNat64 _)
  have hlt : ∀ c : Bool, SBool.eval env (.not (.cmp .ult .W64 (.reg .rsi) (.reg .r15))) = c →
      (c = true ↔ job.tasks ≤ (reg u.data .rsi).toNat) := by
    intro c hc
    subst hc
    simp only [SBool.eval, Sym.eval, ult64, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rw [show (env.regs .r15).toNat = job.tasks from h.r15]
    rfl
  refine walk_thenP hp claimT hwf ⟨trivial, rfl, trivial⟩ hRd hWr hpc hm
    ⟨fun st ⟨hs, hc, hq⟩ ↦ .done _ ?_, fun st ⟨hs, hc, hq⟩ ↦ .done _ ?_, trivial⟩
  · have hd : st.data.dmem = u.data.dmem := hs.dmem_eq_ro hwf rfl
    refine .inl ⟨hq, (hlt _ hc.1).mp rfl, hd, (hs.regs .rsp _ rfl).trans ((sp_at u.data h.rsp).symm.trans h.rsp),
      hs.df.trans h.df, by rw [hd]; exact h.saves⟩
  · have hvn : (reg u.data .rsi).toNat < job.tasks := by
      have := (hlt _ hc.1).not.mp (by simp)
      omega
    obtain ⟨p1, p2, p3, p4⟩ := calls_of (bS := .reg .rdx) (t := .load 1 0 8) (s13 := .load 1 0 8) g hwf h
      (fun _ ↦ rfl) rfl rfl rfl hroom hb hvn hs (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl hle hle hq
    exact .inr ⟨p1, p2, p3, p4⟩

/-- `claim_run_min`, with a bound of the range alone. -/
theorem claim_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data) (h13 : reg u.data .r13 = job.vtable)
    (hb : Batch (reg u.data .rdx)) (hsl : VtableSlotAt u.data.dmem job.vtable vtableCall job.entry)
    (ha : Apart (frame x) 88 (slotAt job) 8) (hpc : u.pc = Host.addrOf (k + 49)) :
    Eventually (Acc x job) (fun st ↦ (st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ (reg u.data .rsi).toNat ∧
      st.data.dmem = u.data.dmem ∧ Out x st.data) ∨
      Calls k x job T (reg u.data .rsi).toNat (reg st.data .rdx).toNat 57 st ∧
        (reg st.data .rdx).toNat ≤ (reg u.data .rsi).toNat + (reg u.data .rdx).toNat ∧
        SameOutside u.data.dmem st.data.dmem (InRange (frame x) 8) ∧ Kept u.data.dmem st.data.dmem) u :=
  (claim_run_min hp g hroom hf h h13 hb hsl ha hpc).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h.2.1 ▸ Nat.min_le_right .., h.2.2⟩

/-- **From the load after a call** (58, or 94 with RBP `1`) to the epilogue, if the loaded value is past the task count,
or to the next quotient (77). -/
theorem back_run_done (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hT : 0 < T) {u : MachineState}
    (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data)
    (hpc : u.pc = Host.addrOf (k + 58) ∨ u.pc = Host.addrOf (k + 94) ∧ reg u.data .rbp = 1) :
    Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧
      ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data ∧ job.tasks ≤ (reg u.data .rax).toNat) ∨
      st.pc = Host.addrOf (k + 77) ∧ At x job T st.data ∧ reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rbp = 1 ∧
        Quot T st.data)) u := by
  have hwf := envL_wf g hf 0
  have hpos : 0 < 4 * T := by omega
  obtain ⟨-, -, dv, dl⟩ := div_at
  have out : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → Out x st.data := fun S st hs h1 h2 ↦
    ⟨(hs.regs .rsp _ h2).trans ((sp_at u.data h.rsp).symm.trans h.rsp), hs.df.trans h.df, by
      rw [hs.dmem_eq hwf h1]; exact h.saves⟩
  have atd : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rbx) → S.reg .r12 = some (.reg .r12) →
      S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) → At x job T st.data :=
    fun S st hs h1 h2 h3 h4 h5 h6 ↦ by
      have o := out S st hs h1 h2
      have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf h1
      exact ⟨o.rsp, (hs.regs .rbx _ h3).trans h.rbx, by rw [keep_reg hs h4]; exact h.r12,
        (hs.regs .r14 _ h5).trans h.r14, by rw [keep_reg hs h6]; exact h.r15, o.df, o.saves⟩
  -- After a division.
  have fin : ∀ {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat}, ParallelDrain.code[j]? = some (divDir w .r12) →
      (w = .W64 → run ParallelDrain.code ParallelDrain.jumpTargets [77] (j + 1) tLoop = some [⟨[], tLoop, .at 77⟩]) →
      (w = .W32 → j + 1 = 77) → ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      st.pc = Host.addrOf (k + j) → S.mem = [] → S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rbx) →
      S.reg .r12 = some (.reg .r12) → S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) →
      S.reg .r13 = some (.reg .r13) → S.reg .rdx = some (.lit 0) → reg st.data .rbp = 1 →
      (low w (reg st.data .rax)).toNat = (reg st.data .rcx).toNat → (w = .W32 → 4 * T < 2 ^ 32) →
      Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧
        ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data ∧ job.tasks ≤ (reg u.data .rax).toNat) ∨
        st.pc = Host.addrOf (k + 77) ∧ At x job T st.data ∧ reg st.data .r13 = reg u.data .r13 ∧
          reg st.data .rbp = 1 ∧ Quot T st.data)) st := by
    intro w hw j hj hop hl S st hs hpc' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have a := atd S st hs h1 h2 h3 h4 h5 h6
    refine (div_to hp g hw hj hop hl hpc' (by rw [hs.dmem_eq hwf h1]; exact hf) a hpos (hs.regs .rdx _ h8) h10 h11).monoR
      fun s ⟨p1, p2, p3, p4, p5⟩ ↦ ⟨p2.trans (hs.dmem_eq hwf h1), .inr ⟨p1, p3,
        (p4 .r13 (by decide) (by decide)).trans (hs.regs .r13 _ h7), (p4 .rbp (by decide) (by decide)).trans h9, p5⟩⟩
  -- The loaded value at the epilogue.
  have past : SBool.eval (envL x u.data 0) (.not (.cmp .ult .W64 (.reg .rax) (.reg .r15))) = true →
      job.tasks ≤ (reg u.data .rax).toNat := fun h1 ↦ by
    simp only [SBool.eval, Sym.eval, ult64] at h1
    rw [← h.r15]
    simpa using h1 (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hT : 0 < T) {u : MachineState}
    (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data)
    (hpc : u.pc = Host.addrOf (k + 58) ∨ u.pc = Host.addrOf (k + 94) ∧ reg u.data .rbp = 1) :
    Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧ ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data) ∨
      st.pc = Host.addrOf (k + 77) ∧ At x job T st.data ∧ reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rbp = 1 ∧
        Quot T st.data)) u := by
  have hwf := envL_wf g hf 0
  have hpos : 0 < 4 * T := by omega
  obtain ⟨-, -, dv, dl⟩ := div_at
  have out : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → Out x st.data := fun S st hs h1 h2 ↦
    ⟨(hs.regs .rsp _ h2).trans ((sp_at u.data h.rsp).symm.trans h.rsp), hs.df.trans h.df, by
      rw [hs.dmem_eq hwf h1]; exact h.saves⟩
  have atd : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rbx) → S.reg .r12 = some (.reg .r12) →
      S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) → At x job T st.data :=
    fun S st hs h1 h2 h3 h4 h5 h6 ↦ by
      have o := out S st hs h1 h2
      have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf h1
      exact ⟨o.rsp, (hs.regs .rbx _ h3).trans h.rbx, by rw [keep_reg hs h4]; exact h.r12,
        (hs.regs .r14 _ h5).trans h.r14, by rw [keep_reg hs h6]; exact h.r15, o.df, o.saves⟩
  -- After a division.
  have fin : ∀ {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat}, ParallelDrain.code[j]? = some (divDir w .r12) →
      (w = .W64 → run ParallelDrain.code ParallelDrain.jumpTargets [77] (j + 1) tLoop = some [⟨[], tLoop, .at 77⟩]) →
      (w = .W32 → j + 1 = 77) → ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      st.pc = Host.addrOf (k + j) → S.mem = [] → S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rbx) →
      S.reg .r12 = some (.reg .r12) → S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) →
      S.reg .r13 = some (.reg .r13) → S.reg .rdx = some (.lit 0) → reg st.data .rbp = 1 →
      (low w (reg st.data .rax)).toNat = (reg st.data .rcx).toNat → (w = .W32 → 4 * T < 2 ^ 32) →
      Eventually (Acc x job) (fun st ↦ st.data.dmem = u.data.dmem ∧ ((st.pc = Host.addrOf (k + 96) ∧ Out x st.data) ∨
        st.pc = Host.addrOf (k + 77) ∧ At x job T st.data ∧ reg st.data .r13 = reg u.data .r13 ∧
          reg st.data .rbp = 1 ∧ Quot T st.data)) st := by
    intro w hw j hj hop hl S st hs hpc' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have a := atd S st hs h1 h2 h3 h4 h5 h6
    refine (div_to hp g hw hj hop hl hpc' (by rw [hs.dmem_eq hwf h1]; exact hf) a hpos (hs.regs .rdx _ h8) h10 h11).monoR
      fun s ⟨p1, p2, p3, p4, p5⟩ ↦ ⟨p2.trans (hs.dmem_eq hwf h1), .inr ⟨p1, p3,
        (p4 .r13 (by decide) (by decide)).trans (hs.regs .r13 _ h7), (p4 .rbp (by decide) (by decide)).trans h9, p5⟩⟩
  -- The width of the division, from the branch before it.
  have small : ∀ c : Bool, SBool.eval (envL x u.data 0) (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64
      (.bin .sub .W64 (.reg .r15) (.reg .rax)) (.reg .r12)) (.lit 32)) (.lit 0)) = c → c = true →
      (reg u.data .r15 - reg u.data .rax).toNat < 2 ^ 32 ∧ (reg u.data .r12).toNat < 2 ^ 32 := by
    rintro c hc rfl
    simp only [SBool.eval, Sym.eval, eq64, sub64, or64, decide_eq_true_eq] at hc
    rw [shr32] at hc
    exact small_of_or hc
  have ax32 : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      S.reg .rax = some (.un .trunc .W32 (.bin .sub .W64 (.reg .r15) (.reg .rax))) →
      S.reg .rcx = some (.bin .sub .W64 (.reg .r15) (.reg .rax)) →
      (reg u.data .r15 - reg u.data .rax).toNat < 2 ^ 32 →
      (low .W32 (reg st.data .rax)).toNat = (reg st.data .rcx).toNat := fun S st hs h1 h2 h3 ↦ by
    have ea : reg st.data .rax = ext .W32 (low .W32 (reg u.data .r15 - reg u.data .rax)) := hs.regs .rax _ h1
    have ec : reg st.data .rcx = reg u.data .r15 - reg u.data .rax := hs.regs .rcx _ h2
    rw [ea, ec]
    have e : (ext .W32 (low .W32 (reg u.data .r15 - reg u.data .rax))).toNat =
        (reg u.data .r15 - reg u.data .rax).toNat := by
      simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
      omega
    exact (low32 (by rw [e]; exact h3)).trans e
  have ax64 : ∀ (S : SState) (st : MachineState), Match (envL x u.data 0) S st.data →
      S.reg .rax = some (.bin .sub .W64 (.reg .r15) (.reg .rax)) →
      S.reg .rcx = some (.bin .sub .W64 (.reg .r15) (.reg .rax)) →
      (low .W64 (reg st.data .rax)).toNat = (reg st.data .rcx).toNat := fun S st hs h1 h2 ↦ by
    have ea : reg st.data .rax = reg u.data .r15 - reg u.data .rax := hs.regs .rax _ h1
    have ec : reg st.data .rcx = reg u.data .r15 - reg u.data .rax := hs.regs .rcx _ h2
    rw [low_W64, ea, ec]
  have t32 : (reg u.data .r12).toNat < 2 ^ 32 → 4 * T < 2 ^ 32 := fun h' ↦ by rw [← h.r12]; exact h'
  rcases hpc with hpc | ⟨hpc, hbp⟩
  · refine frame_walk (ret := 0) hp g backT1 hf h.rsp hpc ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st ⟨hs, _, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, trivial⟩
    · exact .done _ ⟨hs.dmem_eq hwf rfl, .inl ⟨hq, out _ st hs rfl rfl⟩⟩
    · obtain ⟨s1, s2⟩ := small _ hc.1 rfl
      exact fin (.inl rfl) dl (fun h ↦ by cases h) (fun _ ↦ rfl) _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        (hs.regs .rbp _ rfl) (ax32 _ st hs rfl rfl s1) fun _ ↦ t32 s2
    · exact fin (.inr rfl) dv (fun _ ↦ hop2_eq) (fun h ↦ by cases h) _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        (hs.regs .rbp _ rfl) (ax64 _ st hs rfl rfl) fun h ↦ by cases h
  · refine frame_walk (ret := 0) hp g backT2 hf h.rsp hpc ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, hc, hq⟩ ↦ ?_, fun st ⟨hs, _, hq⟩ ↦ ?_, trivial⟩
    · obtain ⟨s1, s2⟩ := small _ hc.1 rfl
      exact fin (.inl rfl) dl (fun h ↦ by cases h) (fun _ ↦ rfl) _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        ((hs.regs .rbp _ rfl).trans hbp) (ax32 _ st hs rfl rfl s1) fun _ ↦ t32 s2
    · exact fin (.inr rfl) dv (fun _ ↦ hop2_eq) (fun h ↦ by cases h) _ st hs hq rfl rfl rfl rfl rfl rfl rfl rfl
        ((hs.regs .rbp _ rfl).trans hbp) (ax64 _ st hs rfl rfl) fun h ↦ by cases h
    · exact .done _ ⟨hs.dmem_eq hwf rfl, .inl ⟨hq, out _ st hs rfl rfl⟩⟩

/-- **From a later quotient to the later `lock xadd`** (84): the range's size in RSI and RAX. -/
theorem next_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) {u : MachineState}
    (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data) (hq : Quot T u.data) (hbp : reg u.data .rbp = 1)
    (hpc : u.pc = Host.addrOf (k + 77)) :
    Eventually (Acc x job) (fun st ↦ st.pc = Host.addrOf (k + 84) ∧ st.data.dmem = u.data.dmem ∧ At x job T st.data ∧
      reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rbp = 1 ∧ reg st.data .rax = reg st.data .rsi ∧
      Batch (reg st.data .rsi)) u := by
  have hwf := envL_wf g hf 0
  refine frame_walk (ret := 0) hp g nextT hf h.rsp hpc ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq'⟩ ↦ .done _ ?_, trivial⟩
  have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf rfl
  refine ⟨hq', hd, ⟨(hs.regs .rsp _ rfl).trans ((sp_at u.data h.rsp).symm.trans h.rsp), (hs.regs .rbx _ rfl).trans h.rbx,
    by rw [keep_reg hs rfl]; exact h.r12, (hs.regs .r14 _ rfl).trans h.r14, by rw [keep_reg hs rfl]; exact h.r15,
    hs.df.trans h.df, by rw [hd]; exact h.saves⟩, keep_reg hs rfl, (keep_reg hs rfl).trans hbp,
    (hs.regs .rax _ rfl).trans (hs.regs .rsi _ rfl).symm, ?_⟩
  rw [show reg st.data .rsi = _ from hs.regs .rsi _ rfl]
  have hr12 : ((envL x u.data 0).regs .r12).toNat = 4 * T := h.r12
  have pos : 4 * T ≤ ((envL x u.data 0).regs .rcx).toNat → 1 ≤ ((envL x u.data 0).regs .rax).toNat := hq
  have hbx : (envL x u.data 0).regs .rbp = 1 := hbp
  simp only [Batch, Sym.eval, SBool.eval, ult64, eq64, hr12, hbx, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  split
  · decide
  · rename_i hc
    have := pos (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega)
    split
    · decide
    · rename_i hc'
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc'
      omega

/-- **From the later `lock xadd`** (85), its old value `v` in RSI and the range's size in RAX: to the epilogue if `v`
is past the task count, else to the call of the trampoline (R13) on the range from `v`, which returns to 93. -/
theorem claim2_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : At x job T u.data)
    (h13 : reg u.data .r13 = job.entry.toBitVec) (hbp : reg u.data .rbp = 1) (hb : Batch (reg u.data .rax))
    (hpc : u.pc = Host.addrOf (k + 85)) :
    Eventually (Acc x job) (fun st ↦ (st.pc = Host.addrOf (k + 96) ∧ job.tasks ≤ (reg u.data .rsi).toNat ∧
      st.data.dmem = u.data.dmem ∧ Out x st.data) ∨
      Calls k x job T (reg u.data .rsi).toNat (reg st.data .rdx).toNat 93 st ∧ reg st.data .rbp = 1 ∧
        (reg st.data .rdx).toNat ≤ (reg u.data .rsi).toNat + (reg u.data .rax).toNat ∧
        SameOutside u.data.dmem st.data.dmem (InRange (frame x) 8) ∧ Kept u.data.dmem st.data.dmem) u := by
  let env := envL x u.data (Host.addrOf (k + 93)).toBitVec
  have hwf := envL_wf g hf (Host.addrOf (k + 93)).toBitVec
  have hlt : ∀ c : Bool, SBool.eval env (.not (.cmp .ult .W64 (.reg .rsi) (.reg .r15))) = c →
      (c = true ↔ job.tasks ≤ (reg u.data .rsi).toNat) := by
    intro c hc
    subst hc
    simp only [SBool.eval, Sym.eval, ult64, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rw [show (env.regs .r15).toNat = job.tasks from h.r15]
    rfl
  refine frame_walk hp g claim2T hf h.rsp hpc ⟨trivial, rfl, trivial⟩
    ⟨fun st ⟨hs, hc, hq⟩ ↦ .done _ ?_, fun st ⟨hs, hc, hq⟩ ↦ .done _ ?_, trivial⟩
  · have hd : st.data.dmem = u.data.dmem := hs.dmem_eq hwf rfl
    refine .inl ⟨hq, (hlt _ hc.1).mp rfl, hd, (hs.regs .rsp _ rfl).trans ((sp_at u.data h.rsp).symm.trans h.rsp),
      hs.df.trans h.df, by rw [hd]; exact h.saves⟩
  · have hvn : (reg u.data .rsi).toNat < job.tasks := by
      have := (hlt _ hc.1).not.mp (by simp)
      omega
    obtain ⟨p1, p2, p3, p4⟩ := calls_of (bS := .reg .rax) (t := .reg .r13) (s13 := .reg .r13) g hwf.toWFRo h
      (fun _ ↦ rfl) rfl rfl rfl hroom hb hvn hs (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl h13 h13 hq
    exact .inr ⟨p1, (keep_reg hs rfl).trans hbp, p2, p3, p4⟩

/-- **The epilogue**: `drain` returns, with the entry's callee-saved registers. -/
theorem leave_run (hp : NativeRustcX64.Placed ParallelDrain.code k) (g : Geo x)
    (hx : Mapped x.dmem (rspOf x) 8) {u : MachineState} (hf : Mapped u.data.dmem (frame x) 88) (h : Out x u.data)
    (hpc : u.pc = Host.addrOf (k + 96)) :
    Eventually (Acc x job) (fun st ↦ st.pc = retOf x ∧ rspOf st.data = rspOf x + 8#64 ∧
      (∀ r, calleeSaved r = true → st.data.regs.get64 r = x.regs.get64 r) ∧ st.data.df = false ∧
      st.data.dmem = u.data.dmem) u := by
  have hwf := envL_wf g hf 0
  have ld : ∀ {o : Nat} {b : BitVec 64},
      WordAt u.data.dmem (frame x + BitVec.ofNat 64 o) 8 b.toNat →
      (envL x u.data 0).load 0 o 8 = b := fun hw ↦ (load_word hw).trans (ofNat_toNat64 _)
  refine frame_walk (ret := 0) hp g leaveT hf h.rsp hpc ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ?_, trivial⟩
  refine ⟨hq.trans (NativeRustcProverX64.Transcript.Sample.load_retOf (fun i ↦ ?_) h.saves.ret hx), ?_, fun r hr ↦ ?_,
    hs.df.trans h.df, hs.dmem_eq hwf rfl⟩
  · show frame x + BitVec.ofNat 64 (80 + i) = _
    rw [← addr_add, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel]
  · refine (hs.regs .rsp _ rfl).trans ?_
    show frame x + BitVec.ofInt 64 88 = _
    bv_omega
  · have hr' := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hs.regs .rbx _ rfl).trans (ld h.saves.rbx)
    · exact (hs.regs .rbp _ rfl).trans (ld h.saves.rbp)
    · exact (hs.regs .r12 _ rfl).trans (ld h.saves.r12)
    · exact (hs.regs .r13 _ rfl).trans (ld h.saves.r13)
    · exact (hs.regs .r14 _ rfl).trans (ld h.saves.r14)
    · exact (hs.regs .r15 _ rfl).trans (ld h.saves.r15)

end

end

end ProverAsm.Threads.DrainWalk
