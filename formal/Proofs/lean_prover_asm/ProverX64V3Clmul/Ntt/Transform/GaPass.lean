module

public import ProverX64V3Clmul.Ntt.Transform.GaWords
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`'s first gathered pass, from its head to its dispatch's edges

- `Call.s461`: 461 to 602. The window's length divided by its `num_ntts` (485 `divq` or 490 `divl`), then the pass's
  words. The stop at 1896 needs `num_ntts = 0`, against `Pre.num_pos`. The source's tag is `3`, so the pass reads the
  lanes: its batch is `8` (`Call.GaAt`), and its words are `gpassWords`' (`Call.PassV`).
- `Call.s602`: 602 to 722 or 619. The code finds `IN_TASK`'s byte `0` and writes `1`, then finds `TOPOLOGY`'s `Once`
  word `0`. It takes the inline path for fewer than two tasks or one thread, else the pool's.
- `Call.s722`: 722 to 728, the inline call. The step is at least `8`, by `ReadsLanes`, so the way out at 452 is not
  taken.
- `Call.to_dispatch` joins them from `__tls_get_addr`'s return: the machine is at 728 (`Call.InlAt`), or at 619
  (`Call.PoolAt`). Neither the task closure nor the pool's code is run.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (add_nat)

set_option Elab.async false

@[expose] public section

/-! ## The facts of the pass -/

section
variable [Kraken.Labels]

/-- **At the pass's dispatch's head** (602): the facts from 461 on, the pass's layers, its step, the batch's bit and the
batch, `8` groups a task, and the pass's words (`Call.PassV`). -/
def Call.GaAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.DAt Sc it g d ∧ (g 83).toNat = c.passG ∧ (g 84).toNat = c.passStep ∧ (g 85).toNat % 256 = 1 ∧ g 86 = 8#64 ∧
    c.PassV g

/-- **Past the dispatch's head**: the facts from 461 on, the pass's layers, step and batch, the task count (ghost `87`)
and the pass's words. -/
def Call.GaN (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.DAt Sc it g d ∧ (g 83).toNat = c.passG ∧ (g 84).toNat = c.passStep ∧ g 86 = 8#64 ∧
    (g 87).toNat = c.passStep / 8 ∧ c.PassV g

/-- **On the inline path**: fewer than two tasks, or one thread. -/
def Call.InlAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.GaN Sc it g d ∧ (c.passStep / 8 < 2 ∨ c.T ≤ 1)

/-- **On the pool's path**: two tasks and two threads or more. -/
def Call.PoolAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.GaN Sc it g d ∧ 2 ≤ c.passStep / 8 ∧ 2 ≤ c.T

end

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-! ## 461 to 602 -/

omit [Host] in
/-- `σ602`'s ghosts. -/
theorem σ602_vals [Kraken.Labels] (S : SState) (E : Env) :
    gOf (σ602 S) E 83 = (regV S .r12).eval E ∧ gOf (σ602 S) E 84 = (regV S .r14).eval E ∧
      gOf (σ602 S) E 85 = (regV S .rbx).eval E ∧ gOf (σ602 S) E 86 = (regV S .r15).eval E :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [Host] in
/-- The batch at a leaf of a pass that reads the lanes: RBX's low byte `1`, R15 `8`. -/
theorem leaf_batch [Kraken.Labels] {S : SState} {E : Env} (h15 : regV S .r15 = .ite gaT3 (.lit 8) (.lit 1))
    (htag : tagOk S = true) (ht3 : gaT3.eval E = true) :
    ((regV S .rbx).eval E).toNat % 256 = 1 ∧ (regV S .r15).eval E = 8#64 := by
  have e15 : (regV S .r15).eval E = 8#64 := by
    rw [h15]
    show (if gaT3.eval E = true then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = _
    rw [ht3]
    rfl
  rcases tag_of_ok htag E with h | ⟨-, h2⟩
  · exact h
  · rw [e15] at h2
    exact absurd h2 (by decide)

/-- **A leaf into `c602`** of a pass that reads the lanes: `Call.GaAt`. -/
theorem Call.leaf602 (hp : Pre c) (hit : c.ItOk it) {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own)) {S : SState}
    (hL : LeafL S) (hv : c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hm : Match (c461k.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + c602.i)) :
    c.Lands k c602 (c.GaAt Sc it) s := by
  obtain ⟨hok, hcov, h12, h14, h15, htag⟩ := hL
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have h2 : (g 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  obtain ⟨eG, eStep⟩ := hA.p.vals hp h2 (E := c461k.envAt k g st.data) rfl
  obtain ⟨hbx, hr15⟩ := leaf_batch (E := c461k.envAt k g st.data) h15 htag (gaT3_eval hA.p.tag)
  obtain ⟨s83, s84, s85, s86⟩ := σ602_vals S (c461k.envAt k g st.data)
  obtain ⟨-, -, hG64, hstep⟩ := Call.pass_lt hp hA.p.plan.2.2.2.2.2.2.2.2.2
  refine ⟨gOf (σ602 S) (c461k.envAt k g st.data), Call.gaEdge (A := c461k) (B := c602) (σ := σ602 S)
    (P' := c.GaAt Sc it) hp hit rfl rfl rfl rfl hA hA.p hm hpc hok hcov (σ602_ge S) fun hD' =>
      ⟨hD', ?_, ?_, ?_, ?_, hv⟩⟩
  · rw [s83, h12, eG, toNat_lit hG64]
  · rw [s84, h14, eStep, toNat_lit hstep]
  · rw [s85]
    exact hbx
  · rw [s86]
    exact hr15

/-- **The divisions' results as ghosts**: `90`, `91` for the 64-bit one, `92`, `93` for the 32-bit one. -/
theorem Call.ghosts461 {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own)) (q m : BitVec 64) :
    ∃ g1, At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g1 st (rtRel c.σ.own) ∧
      g1 90 = q ∧ g1 91 = m ∧ g1 92 = q ∧ g1 93 = m := by
  obtain ⟨f90, f91, f92, f93⟩ := c461k_free
  have hrs : ∀ j, 90 ≤ j → ∀ x ∈ c461k.rs, x.1 ≠ j := fun j hj x hx => by
    have : ∀ x ∈ c461k.rs, x.1 < 90 := by decide
    have := this x hx
    omega
  have upd : ∀ (g' : Nat → BitVec 64) (j : Nat) (x : BitVec 64),
      At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g' st (rtRel c.σ.own) → 90 ≤ j →
      stFree (some j) c461k.S = true →
      At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) (setG g' j x) st (rtRel c.σ.own) :=
    fun g' j x hA' hj hS => hA'.update (by omega) (hrs j hj) hS (fun _ => Iff.rfl)
      (hA'.p.congr fun i hi => setG_ne (by omega))
  have a1 := upd g 90 q hA (by decide) f90
  have a2 := upd _ 91 m a1 (by decide) f91
  have a3 := upd _ 92 q a2 (by decide) f92
  have a4 := upd _ 93 m a3 (by decide) f93
  refine ⟨_, a4, ?_, ?_, ?_, ?_⟩
  · rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_eq]

omit [Host] in
/-- With the tag `3`, a leaf for the replicas does not run. -/
theorem no_rep [Kraken.Labels] {E : Env} (ht3 : gaT3.eval E = true) (h : SBool.eval E (.not gaT3) = true) : False := by
  change (!gaT3.eval E) = true at h
  rw [ht3] at h
  cases h

omit [Host] in
/-- With the tag `3`, a leaf for the source in place does not run. -/
theorem no_inPl [Kraken.Labels] {E : Env} (hlow : tagLowB.eval E = true) (h : tagLowB.eval E = false) : False := by
  rw [hlow] at h
  cases h

/-- **After the 32-bit division** (491): `c602`. -/
theorem Call.s491 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own))
    (hv : ∀ S b, LeafW S 92 b → c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hpc : s.pc = Host.addrOf (k + 491)) (hm : Match (c461k.envAt k g st.data) (afterDiv 92 93 w461.S1) s.data) :
    Eventually (step1 Host.exe) (c.Lands k c602 (c.GaAt Sc it)) s := by
  have ht3 : gaT3.eval (c461k.envAt k g st.data) = true := gaT3_eval hA.p.tag
  have hlow : tagLowB.eval (c461k.envAt k g st.data) = true := tagLowB_eval hA.p.tag
  exact walk_then hk w491 hA.wf
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun _ ⟨_, ⟨_, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim, fun _ ⟨_, ⟨_, _, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim,
      fun _ ⟨_, ⟨_, _, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim,
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w491L_2 (hv _ _ w491W_2) hm hpc),
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w491L_2 (hv _ _ w491W_2) hm hpc),
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w491L_3 (hv _ _ w491W_3) hm hpc),
      fun _ ⟨_, ⟨_, h2, _⟩, _⟩ => (no_inPl hlow h2).elim, fun _ ⟨_, ⟨_, _, h2, _⟩, _⟩ => (no_inPl hlow h2).elim,
      fun _ ⟨_, ⟨_, _, h2, _⟩, _⟩ => (no_inPl hlow h2).elim, trivial⟩

/-- **After the 64-bit division** (486): `c602`. -/
theorem Call.s486 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own))
    (hv : ∀ S b, LeafW S 90 b → c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hpc : s.pc = Host.addrOf (k + 486)) (hm : Match (c461k.envAt k g st.data) (afterDiv 90 91 w461.S1) s.data) :
    Eventually (step1 Host.exe) (c.Lands k c602 (c.GaAt Sc it)) s := by
  have ht3 : gaT3.eval (c461k.envAt k g st.data) = true := gaT3_eval hA.p.tag
  have hlow : tagLowB.eval (c461k.envAt k g st.data) = true := tagLowB_eval hA.p.tag
  exact walk_then hk w486 hA.wf
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun _ ⟨_, ⟨_, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim, fun _ ⟨_, ⟨_, _, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim,
      fun _ ⟨_, ⟨_, _, h1, _, _⟩, _⟩ => (no_rep ht3 h1).elim,
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w486L_2 (hv _ _ w486W_2) hm hpc),
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w486L_2 (hv _ _ w486W_2) hm hpc),
      fun _ ⟨hm, _, hpc⟩ => .done _ (Call.leaf602 hp hit hA w486L_3 (hv _ _ w486W_3) hm hpc),
      fun _ ⟨_, ⟨_, h2, _⟩, _⟩ => (no_inPl hlow h2).elim, fun _ ⟨_, ⟨_, _, h2, _⟩, _⟩ => (no_inPl hlow h2).elim,
      fun _ ⟨_, ⟨_, _, h2, _⟩, _⟩ => (no_inPl hlow h2).elim, trivial⟩

/-- **The registers at the divisions**: RAX the window's length, R11 its `num_ntts`, RDX `0`. -/
theorem div_regs {E : Env} {d : MachineData} (hm : Match E w461.S1 d) {L n : Nat}
    (l8 : E.load 1 8 8 = BitVec.ofNat 64 L) (l16 : E.load 1 16 8 = BitVec.ofNat 64 n) :
    d.regs.get64 .rax = BitVec.ofNat 64 L ∧ d.regs.get64 .r11 = BitVec.ofNat 64 n ∧ d.regs.get64 .rdx = 0 := by
  obtain ⟨rax1, rdx1, r111⟩ := w461_div
  exact ⟨(hm.regs .rax _ rax1).trans l8, (hm.regs .r11 _ r111).trans l16, hm.regs .rdx _ rdx1⟩

/-- **The 32-bit division** (490), both operands below `2^32`. -/
theorem Call.s490 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own)) {L n : Nat}
    (l8 : (c461k.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 L)
    (l16 : (c461k.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 n) (hL : L < 2 ^ 32) (hn : n < 2 ^ 32)
    (hn0 : 0 < n) (e92 : g 92 = BitVec.ofNat 64 (L / n)) (e93 : g 93 = BitVec.ofNat 64 (L % n))
    (hv : ∀ S b, LeafW S 92 b → c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hpc : s.pc = Host.addrOf (k + 490)) (hm : Match (c461k.envAt k g st.data) w461.S1 s.data) :
    Eventually (step1 Host.exe) (c.Lands k c602 (c.GaAt Sc it)) s := by
  obtain ⟨dt, pc⟩ := s
  change pc = Host.addrOf (k + 490) at hpc
  subst hpc
  change Match _ w461.S1 dt at hm
  obtain ⟨hrax, hr11, hrdx⟩ := div_regs hm l8 l16
  obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat hL hn
  exact Eventually.bind (step_div (Or.inl rfl) (r := .r11) (i := 92) (j := 93)
    (placed_infix hk code_div461.2) hm (by rw [hrdx]; rfl)
    (by rw [hr11]; exact ProverAsm.Commit.X64.Absorb.low32_ne hn hn0)
    (by rw [hrax, hr11, hq]; exact e92) (by rw [hrax, hr11, hr]; exact e93)) fun _ ⟨hps, hms⟩ =>
      Call.s491 hp hk hit hA hv hps hms

/-- **The 64-bit division** (485). -/
theorem Call.s485 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own)) {L n : Nat}
    (l8 : (c461k.envAt k g st.data).load 1 8 8 = BitVec.ofNat 64 L)
    (l16 : (c461k.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 n) (hL : L < 2 ^ 64) (hn : n < 2 ^ 64)
    (hn0 : 0 < n) (e90 : g 90 = BitVec.ofNat 64 (L / n)) (e91 : g 91 = BitVec.ofNat 64 (L % n))
    (hv : ∀ S b, LeafW S 90 b → c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)))
    (hpc : s.pc = Host.addrOf (k + 485)) (hm : Match (c461k.envAt k g st.data) w461.S1 s.data) :
    Eventually (step1 Host.exe) (c.Lands k c602 (c.GaAt Sc it)) s := by
  obtain ⟨dt, pc⟩ := s
  change pc = Host.addrOf (k + 485) at hpc
  subst hpc
  change Match _ w461.S1 dt at hm
  obtain ⟨hrax, hr11, hrdx⟩ := div_regs hm l8 l16
  obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Absorb.div64_apply L n hL hn
  exact Eventually.bind (step_div (Or.inr rfl) (r := .r11) (i := 90) (j := 91)
    (placed_infix hk code_div461.1) hm (by rw [hrdx]; rfl)
    (by rw [hr11]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hn hn0)
    (by rw [hrax, hr11, hq]; exact e90) (by rw [hrax, hr11, hr]; exact e91)) fun _ ⟨hps, hms⟩ =>
      Call.s486 hp hk hit hA hv hps hms

omit [Host] in
/-- The two conditions of `w461`, on the window's length `L` and its `num_ntts` `n`. -/
theorem div_conds [Kraken.Labels] {E : Env} {L n : Nat} (l8 : E.load 1 8 8 = BitVec.ofNat 64 L)
    (l16 : E.load 1 16 8 = BitVec.ofNat 64 n) (hL : L < 2 ^ 64) (hn : n < 2 ^ 64) :
    (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) = true →
        n = 0) ∧
      (CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 16 8))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true → L < 2 ^ 32 ∧ n < 2 ^ 32) := by
  rw [l8, l16, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hL hn, ProverAsm.Commit.X64.Absorb.and_self_apply,
    cmp_eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 0)]
  refine ⟨fun h => ?_, fun h => of_decide_eq_true h⟩
  have h1 := congrArg BitVec.toNat (of_decide_eq_true h)
  rwa [toNat_lit hn, toNat_lit (show 0 < 2 ^ 64 by decide)] at h1

/-- **From the pass's head to its dispatch's head**: `c602` with `Call.GaAt`. The stop at 1896 is refuted. -/
theorem Call.s461 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {st : MachineState} (hA : c.Lands k c461k (c.DAt Sc it) st) :
    Eventually (step1 Host.exe) (c.Lands k c602 (c.GaAt Sc it)) st := by
  obtain ⟨g0, hA0⟩ := hA
  obtain ⟨_, _, -, -, hwin, hrcx, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hL : c.a.windowRows * c.a.numNtts < 2 ^ 64 := hwin.2.1.1
  have hn : c.a.numNtts < 2 ^ 64 := hwin.2.2.1.1
  obtain ⟨g, hA, e90, e91, e92, e93⟩ := Call.ghosts461 hA0
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))
  have hl := Call.loads461 hp hit harg hSc hA
  have l8 := hl.len
  have l16 := hl.num
  have h2 : (g 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have hv : ∀ {q : Nat}, g q = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts) →
      ∀ {S : SState} {b : Bool}, LeafW S q b → c.PassV (gOf (σ602 S) (c461k.envAt k g st.data)) := fun hq _ _ hW =>
    Call.passV hp hA.p h2 rfl hl (by rw [hq, Nat.mul_div_cancel _ hn0]) hW
  obtain ⟨c0, c32⟩ := div_conds l8 l16 hL hn
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA w461 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 1896, the stop for `num_ntts = 0`
    exact absurd (c0 hc.1) (Nat.ne_of_gt hn0)
  · obtain ⟨hL32, hn32⟩ := c32 hc.1
    exact Call.s490 hp hk hit hA l8 l16 hL32 hn32 hn0 e92 e93 (fun _ _ hW => hv e92 hW) hpc hm
  · exact Call.s485 hp hk hit hA l8 l16 hL hn hn0 e90 e91 (fun _ _ hW => hv e90 hW) hpc hm

/-! ## 602 to the dispatch's edges -/

omit [Host] in
/-- **The two tests of the dispatch's head**: fewer than two tasks, one thread or none. -/
theorem head_tests [Kraken.Labels] {E : Env} {n T perf eff : Nat} (hn : (gaN.eval E).toNat = n)
    (t0 : E.load 5 0 8 = BitVec.ofNat 64 perf) (t8 : E.load 5 8 8 = BitVec.ofNat 64 eff) (hT : T = perf + eff)
    (hT60 : T < 2 ^ 60) :
    SBool.eval E (.cmp .ult .W64 gaN (.lit 2)) = decide (n < 2) ∧
      SBool.eval E (.or (.cmp .ult .W64 topoN (.lit 1)) (.cmp .eq .W64 topoN (.lit 1))) = decide (T ≤ 1) := by
  have hTo : (topoN.eval E).toNat = T := by
    show (BinOp.apply .add .W64 (E.load 5 8 8) (E.load 5 0 8)).toNat = _
    rw [t8, t0, add_nat, toNat_lit (show eff + perf < 2 ^ 64 by omega)]
    omega
  constructor
  · show CmpOp.apply .ult .W64 (gaN.eval E) (BitVec.ofNat 64 2) = _
    rw [cmp_ult, hn, toNat_lit (show 2 < 2 ^ 64 by decide)]
  · rw [le_eval, hTo]
    rfl

omit [Host] in
/-- `σ87`'s ghosts. -/
theorem σ87_vals [Kraken.Labels] (E : Env) : gOf σ87 E 87 = gaN.eval E ∧ ∀ j, j ≠ 87 → gOf σ87 E j = E.vars j := by
  refine ⟨rfl, fun j hj => gOf_none ?_ E⟩
  have h : (j == 87) = false := by simpa using hj
  simp only [σ87, List.lookup, h]

/-- **A leaf of the dispatch's head**, at `B`, with the task count. -/
theorem Call.leafN (hp : Pre c) (hit : c.ItOk it) {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c602 (c.GaAt Sc it) g st (rtRel c.σ.own)) {B : Cut2}
    (hBr : B.rs = gaRs) (hBa : B.aliases = gaA) (hBb : B.bounds = []) {S : SState}
    (hm : Match (c602.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ87 c602 B 8 S dirtyG = true) (hcov : (c602.dirty ++ dirtyG).all (covered σ87 [] c602 B) = true)
    {Q : Prop} (hQ : Q) : c.Lands k B (fun g d => c.GaN Sc it g d ∧ Q) s := by
  obtain ⟨hD, h83, h84, h85, h86, hv⟩ := hA.p
  obtain ⟨s87, slo⟩ := σ87_vals (c602.envAt k g st.data)
  have hn : (gaN.eval (c602.envAt k g st.data)).toNat = c.passStep / 8 :=
    (gaN_eval (E := c602.envAt k g st.data) h85).trans (congrArg (· / 8) h84)
  refine ⟨gOf σ87 (c602.envAt k g st.data), Call.gaEdge (A := c602) (B := B) (σ := σ87)
    (P' := fun g d => c.GaN Sc it g d ∧ Q) hp hit rfl hBr hBa hBb hA hD hm hpc hok hcov (by decide)
    fun hD' => ⟨⟨hD', ?_, ?_, ?_, ?_, hv.congr fun j hj => slo j (by omega)⟩, hQ⟩⟩
  · rw [slo 83 (by decide)]
    exact h83
  · rw [slo 84 (by decide)]
    exact h84
  · rw [slo 86 (by decide)]
    exact h86
  · rw [s87]
    exact hn

/-- **The dispatch's head**: `IN_TASK` read `0` and set, `TOPOLOGY` read; the inline path (`c722`) or the pool's
(`c619`). -/
theorem Call.s602 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {st : MachineState} (hA : c.Lands k c602 (c.GaAt Sc it) st) :
    Eventually (step1 Host.exe) (fun s => c.Lands k c722 (c.InlAt Sc it) s ∨ c.Lands k c619 (c.PoolAt Sc it) s) st := by
  obtain ⟨g, hA⟩ := hA
  have hD : c.DAt Sc it g st.data := hA.p.1
  have hn : (gaN.eval (c602.envAt k g st.data)).toNat = c.passStep / 8 :=
    (gaN_eval (E := c602.envAt k g st.data) hA.p.2.2.2.1).trans (congrArg (· / 8) hA.p.2.2.1)
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, -⟩ := hp.topo
  have t0 : (c602.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 perf :=
    Call.DAt.topo_load hp hit harg hSc (A := c602) rfl hA hD (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 : (c602.envAt k g st.data).load 5 8 8 = BitVec.ofNat 64 eff :=
    Call.DAt.topo_load hp hit harg hSc (A := c602) rfl hA hD (by decide) hw8
  obtain ⟨hult, hone⟩ := head_tests hn t0 t8 hTpe hp.T_lt
  refine At2.walk (cuts := [619, 722, 758, 1497]) (jt := jt) hk hA w602 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- fewer than two tasks
    have h0 : c.passStep / 8 < 2 := of_decide_eq_true (hult.symm.trans hc.1)
    exact .done _ (Or.inl (Call.leafN hp hit hA (B := c722) rfl rfl rfl hm hpc w602_0 w602_cov.1
      (Q := c.passStep / 8 < 2 ∨ c.T ≤ 1) (Or.inl h0)))
  · -- one thread
    have h0 : c.T ≤ 1 := of_decide_eq_true (hone.symm.trans hc.1)
    exact .done _ (Or.inl (Call.leafN hp hit hA (B := c722) rfl rfl rfl hm hpc w602_1 w602_cov.1
      (Q := c.passStep / 8 < 2 ∨ c.T ≤ 1) (Or.inr h0)))
  · -- two tasks and two threads or more
    have h0 : ¬ c.T ≤ 1 := of_decide_eq_false (hone.symm.trans hc.1)
    have h1 : ¬ c.passStep / 8 < 2 := of_decide_eq_false (hult.symm.trans hc.2.1)
    exact .done _ (Or.inr (Call.leafN hp hit hA (B := c619) rfl rfl rfl hm hpc w602_2 w602_cov.2
      (Q := 2 ≤ c.passStep / 8 ∧ 2 ≤ c.T) ⟨by omega, by omega⟩))

/-- **The inline path to its call** (728): the step is at least the batch, so the way out at 452 is not taken. -/
theorem Call.s722 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {st : MachineState} (hA : c.Lands k c722 (c.InlAt Sc it) st) :
    Eventually (step1 Host.exe) (c.Lands k c728 (c.InlAt Sc it)) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨⟨hD, h83, h84, h86, h87, hv⟩, hw⟩ := hA.p
  have h8 : 8 ≤ c.passStep := Call.eight_le_step hD.plan.2.2.2.2.2.2.2.2.2
  refine At2.walk (cuts := [452, 728]) (jt := jt) hk hA w722 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 452: the batch above the step
    have h0 : decide ((g 84).toNat < (g 86).toNat) = true :=
      (gt_eval (c722.envAt k g st.data) (.var 86) (.var 84)).symm.trans hc.1
    have h1 := of_decide_eq_true h0
    rw [h84, h86] at h1
    have h2 : (8#64).toNat = 8 := rfl
    omega
  · have slo : ∀ j, gOf [] (c722.envAt k g st.data) j = g j := fun _ => rfl
    refine .done _ ⟨gOf [] (c722.envAt k g st.data), Call.gaEdge (A := c722) (B := c728) (σ := [])
      (P' := c.InlAt Sc it) hp hit rfl rfl rfl rfl hA hD hm hpc w722_1 w722_cov rfl
      fun hD' => ⟨⟨hD', ?_, ?_, ?_, ?_, hv.congr fun j _ => slo j⟩, hw⟩⟩
    · rw [slo]
      exact h83
    · rw [slo]
      exact h84
    · rw [slo]
      exact h86
    · rw [slo]
      exact h87

/-- **From `__tls_get_addr`'s return to the first dispatch**: the inline call of the pass's task closure (728), or the
pool's path (619), each before it runs, with the memory, the runtime and `IN_TASK` set. -/
theorem Call.to_dispatch (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel) {s0 s : MachineState}
    (hA : c.AfterTls k Sc tb s0 s) (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe)
      (fun s' => c.Lands k c728 (c.InlAt Sc it) s' ∨ c.Lands k c619 (c.PoolAt Sc it) s') s := by
  refine (Call.s439 hp hk hit he hA.1 hb).bind fun s1 h1 => ?_
  refine (Call.s461 hp hk hit harg hSc h1).bind fun s2 h2 => ?_
  refine (Call.s602 hp hk hit harg hSc h2).bind fun s3 h3 => ?_
  rcases h3 with h3 | h3
  · exact (Call.s722 hp hk hit h3).mono fun _ h => .inl h
  · exact .done _ (.inr h3)

end

end

#guard_axioms Call.s461
#guard_axioms Call.s602
#guard_axioms Call.s722
#guard_axioms Call.to_dispatch

end ProverX64V3Clmul.Ntt.Transform
