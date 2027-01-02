module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Steps
public import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import all ProverX64V3Clmul.Runtime.Threads.Drain.Walks

/-!
# The counter's five accesses, each one step from any memory (threads, step 1c)

The other threads write `drain`'s counter, so each access of it is one step whose result is the word it finds, from
whatever memory it finds (`Lift.stepAt_any`), not a step of a confined run. Each is one instruction: `oneStep` checks
that the symbolic executor steps it from `tCtr` (the counter's word as the only region, RBX 128 bytes below it) to a
given state, and `oneStep_sound` makes that one machine step (`step1Acc_of_interp`), not a run.

- `ctr_load`: the loads at 20 (into RDX), 57 and 93 (into RAX) give the word read, and change nothing else;
- `ctr_xadd`: the `lock xadd` at 48 and 84 gives RSI the old word and adds RSI's value to it.
-/

namespace ProverAsm.Threads.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (inRange_ofNat wordAt_of_write)
open ProverAsm.Runtime.DrainWalk (load_word add64)

@[expose] public section

/-- The directive `j` of `code` is a scalar instruction that the symbolic executor steps from `S` to `S'`, falling
through. -/
def oneStep (code : List Directive) (j : Nat) (S S' : SState) : Bool :=
  match code[j]? with
  | some (.instr (.regular .W64 w op)) => stepD (.instr (.regular .W64 w op)) S == some (S', .fall)
  | _ => false

/-- The environment of a counter access: the counter's word alone. -/
abbrev envC (m : MachineData) (c : BitVec 64) : Env := Env.ofMachine m [(c, 8)]

/-- At a load of the counter: its word alone and read-only, RBX 128 bytes below it. -/
def tCtrRo : SState := initRo [0] [8] [(.rbx, .ptr 0 (-128))]

/-- The state after directive `j` of `drain` from `tCtrRo`. -/
def ctrRoS (j : Nat) : SState :=
  match ParallelDrain.code[j]? with
  | some d => ((stepD d tCtrRo).map (·.1)).getD (init [])
  | none => init []

end

public section

section
variable [Host] {k : Nat}

/-- **One directive of positive size is one step**: its semantics from its address. -/
theorem step1Acc_of_interp {d : Directive} {p : Program} {j : Nat} (hdp : (d :: p).IsInfixAt Host.prog j)
    (hz : 0 < Host.layout.size j) {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ (fun s' => .done ⟨s', Host.addrOf (j + 1)⟩)
      (fun a s' => .done ⟨s', a⟩)).AllAcc Rd Wr post) :
    step1Acc Rd Wr Host.exe ⟨s, Host.addrOf j⟩ post := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  unfold step1Acc Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]
  simp only [Directives.interp, hsucc] at h ⊢
  exact h

omit [Host] in
/-- A directive `oneStep` checks is one of the code's. -/
theorem oneStep_lt {code : List Directive} {j : Nat} {S S' : SState} (h : oneStep code j S S' = true) :
    j < code.length := by
  unfold oneStep at h
  split at h
  · rename_i hj
    exact (List.getElem?_eq_some_iff.mp hj).1
  · exact absurd h (by decide)

/-- What `oneStep` checks is at a place of the code, of positive size. -/
theorem oneStep_placed {code : List Directive} (hp : Placed code k) {j : Nat} {S S' : SState}
    (h : oneStep code j S S' = true) :
    ∃ d, [d].IsInfixAt Host.prog (k + j) ∧ 0 < Host.layout.size (k + j) := by
  unfold oneStep at h
  split at h
  · rename_i w op hj
    have hk := Cfg.placed_infix hp hj
    refine ⟨_, hk, ?_⟩
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  · cases h

/-- **`oneStep` is one machine step** to a state that `S'` describes. -/
theorem oneStep_sound {code : List Directive} (hp : Placed code k) {j : Nat} {S S' : SState}
    (h : oneStep code j S S' = true) {env : Env} (hwf : env.WFRo) {m : MachineData} (hm : Match env S m) :
    step1Acc env.Rd env.Wr Host.exe ⟨m, Host.addrOf (k + j)⟩
      (fun st ↦ Match env S' st.data ∧ st.pc = Host.addrOf (k + j + 1)) := by
  unfold oneStep at h
  split at h
  · rename_i w op hj
    have hk := Cfg.placed_infix hp hj
    have hz : 0 < Host.layout.size (k + j) := by
      unfold Kraken.Layout.size
      rw [hk.cons.1]
      exact Host.layout.instrSize_pos _
    exact step1Acc_of_interp hk hz (stepOp_ok op S S' .fall m ⟨Host.addrOf (k + j), Host.addrOf (k + j + 1)⟩ hwf hm
      (eq_of_beq h) fun _ h => by cases h)
  · cases h

/-- The counter's environment is well formed and describes `m` from `tCtr`. -/
theorem envC_ok {m : MachineData} {p : BitVec 64} (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    (envC m (p + BitVec.ofNat 64 poolCounter)).WF ∧ Match (envC m (p + BitVec.ofNat 64 poolCounter)) tCtr m := by
  refine ⟨Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · unfold NoWrap poolBytes poolCounter at *
    bv_omega
  · show reg m .rbx = p + BitVec.ofNat 64 poolCounter + BitVec.ofInt 64 (-128)
    rw [hb, BitVec.add_assoc, show BitVec.ofNat 64 poolCounter + BitVec.ofInt 64 (-128) = 0#64 by decide,
      BitVec.add_zero]

/-- The counter's load in `envC`. -/
theorem envC_load {m : MachineData} {c : BitVec 64} (hmap : Mapped m.dmem c 8) :
    (envC m c).load 0 0 8 = BitVec.ofNat 64 (wordOf m.dmem c 8) :=
  load_word (env := envC m c) (r := 0) (o := 0) (by
    show WordAt m.dmem (c + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact ⟨hmap, rfl⟩)

/-- **A load of the counter** (`S'` the walk's state after it, into `g`): from any memory in which the counter's
word is data, it gives `g` the word and changes nothing else. -/
theorem ctr_load (hp : Placed ParallelDrain.code k) {j : Nat} {g : Reg64} {S' : SState}
    (hj : oneStep ParallelDrain.code j tCtr S' = true) (hg : S'.reg g = some (.load 0 0 8)) (hmem : S'.mem = [])
    (hrest : ∀ r, r ≠ g → S'.reg r = tCtr.reg r) {m : MachineData} {p : BitVec 64} (hb : reg m .rbx = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data g = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      ∀ r, r ≠ g → reg st.data r = reg m r := by
  obtain ⟨hwf, hm⟩ := envC_ok hb hnw hmap
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((oneStep_sound hp hj hwf.toWFRo hm).post ?_)
  rintro st ⟨hs, hpc⟩
  refine ⟨hpc, hs.dmem_eq hwf hmem, hs.df, (hs.regs g _ hg).trans (envC_load hmap), fun r hr ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, tCtr.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
  exact (hs.regs r v ((hrest r hr).trans hv)).trans (hm.regs r v hv).symm

/-- **The `lock xadd` of RSI to the counter** (`S'` the walk's state after it): from any memory in which the
counter's word is data, it gives RSI the old word, writes the sum to the counter's word, and changes nothing else. -/
theorem ctr_xadd (hp : Placed ParallelDrain.code k) {j : Nat} {S' : SState}
    (hj : oneStep ParallelDrain.code j tCtr S' = true) (hg : S'.reg .rsi = some (.load 0 0 8))
    (hmem : S'.mem = [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.reg .rsi)⟩])
    (hrest : ∀ r, r ≠ .rsi → S'.reg r = tCtr.reg r) {m : MachineData} {p : BitVec 64} (hb : reg m .rbx = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧ st.data.df = m.df ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg m r) ∧
      SameOutside m.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolCounter) 8) ∧ Kept m.dmem st.data.dmem ∧
      WordAt st.data.dmem (p + BitVec.ofNat 64 poolCounter) 8
        ((wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8 + (reg m .rsi).toNat) % 2 ^ 64) := by
  obtain ⟨hwf, hm⟩ := envC_ok hb hnw hmap
  have hnw8 : (p + BitVec.ofNat 64 poolCounter).toNat + 8 ≤ 2 ^ 64 := by
    unfold NoWrap poolBytes poolCounter at *
    bv_omega
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((oneStep_sound hp hj hwf.toWFRo hm).post ?_)
  rintro st ⟨hs, hpc⟩
  refine ⟨hpc, hs.df, (hs.regs .rsi _ hg).trans (envC_load hmap), fun r hr ↦ ?_, fun q hq ↦ ?_,
    hs.kept_ro hwf.toWFRo, ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, tCtr.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hs.regs r v ((hrest r hr).trans hv)).trans (hm.regs r v hv).symm
  · refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw, b, sz, hb', hlo, hhi⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    cases hb'
    rw [inRange_iff hnw8]
    exact ⟨by simpa using hlo, by simpa using hhi⟩
  · have h := wordAt_of_write hs (r := 0) (b := p + BitVec.ofNat 64 poolCounter) (sz := 8) rfl (o := 0) (n := 8)
      (by decide) (v := .bin .add .W64 (.load 0 0 8) (.reg .rsi)) (by rw [hmem]; decide)
      (x := (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8 + (reg m .rsi).toNat) % 2 ^ 64) (by
        simp only [Sym.eval, add64, envC_load hmap]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (wordOf_lt_pow m.dmem (p + BitVec.ofNat 64 poolCounter) 8)]
        exact Nat.mod_mod_of_dvd _ (by decide))
    rwa [BitVec.add_zero] at h

/-- **A step from `tCtr` writes only the counter's word.** -/
theorem ctr_wr (hp : Placed ParallelDrain.code k) {j : Nat} {S' : SState} (hj : oneStep ParallelDrain.code j tCtr S' = true)
    {m : MachineData} {p : BitVec 64} (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (InRange (p + BitVec.ofNat 64 poolCounter) 8) Host.exe ⟨m, Host.addrOf (k + j)⟩
      fun _ ↦ True := by
  obtain ⟨hwf, hm⟩ := envC_ok hb hnw hmap
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun q hq ↦ ?_)
    ((oneStep_sound hp hj hwf.toWFRo hm).post fun _ _ ↦ trivial)
  obtain ⟨r, b, n, hr, -, i, hi, rfl, -⟩ := hq
  match r, hr with
  | 0, hr =>
    cases hr
    exact inRange_ofNat hi (by decide)
  | _ + 1, hr => simp at hr

/-! ## The five accesses -/

omit [Host] in theorem ok20 : oneStep ParallelDrain.code 20 tCtr ctr20.S0 = true := by decide +kernel
omit [Host] in theorem ok48 : oneStep ParallelDrain.code 48 tCtr ctr48.S0 = true := by decide +kernel
omit [Host] in theorem ok57 : oneStep ParallelDrain.code 57 tCtr ctr57.S0 = true := by decide +kernel
omit [Host] in theorem ok84 : oneStep ParallelDrain.code 84 tCtr ctr84.S0 = true := by decide +kernel
omit [Host] in theorem ok93 : oneStep ParallelDrain.code 93 tCtr ctr93.S0 = true := by decide +kernel
omit [Host] in theorem ok20R : oneStep ParallelDrain.code 20 tCtrRo (ctrRoS 20) = true := by decide +kernel
omit [Host] in theorem ok57R : oneStep ParallelDrain.code 57 tCtrRo (ctrRoS 57) = true := by decide +kernel
omit [Host] in theorem ok93R : oneStep ParallelDrain.code 93 tCtrRo (ctrRoS 93) = true := by decide +kernel

/-- **A load of the counter writes nothing**: the step from `tCtrRo`, the counter read-only, is accepted. -/
theorem ctr_nowr (hp : Placed ParallelDrain.code k) {j : Nat} {S' : SState}
    (hj : oneStep ParallelDrain.code j tCtrRo S' = true) {m : MachineData} {p : BitVec 64} (hb : reg m .rbx = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun _ ↦ True := by
  have hwf := (envC_ok hb hnw hmap).1
  have hwr : ({ Env.ofMachine m [(p + BitVec.ofNat 64 poolCounter, 8)] with roRegions := [0] } : Env).WFRo :=
    Env.wf_of_ro ⟨⟨hmap, hwf.noWrap 0 _ _ rfl⟩, trivial⟩ fun r _ _ _ _ _ hr _ hb _ ↦ by
      match r, hb with
      | 0, _ => exact absurd (List.mem_singleton_self 0) hr
      | _ + 1, hb => simp at hb
  have hm : Match { Env.ofMachine m [(p + BitVec.ofNat 64 poolCounter, 8)] with roRegions := [0] } tCtrRo m :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by
      show reg m .rbx = p + BitVec.ofNat 64 poolCounter + BitVec.ofInt 64 (-128)
      rw [hb, BitVec.add_assoc, show BitVec.ofNat 64 poolCounter + BitVec.ofInt 64 (-128) = 0#64 by decide,
        BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun q hq ↦ ?_)
    ((oneStep_sound hp hj hwr hm).post fun _ _ ↦ trivial)
  obtain ⟨r, b, n, hr, hro, -⟩ := hq
  match r, hr with
  | 0, _ => exact hro (List.mem_singleton_self 0)
  | _ + 1, hr => simp at hr

variable {m : MachineData} {p : BitVec 64}

/-- **The counter's first load** (20), into RDX. -/
theorem load20 (hp : Placed ParallelDrain.code k) (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 20)⟩ fun st ↦
      st.pc = Host.addrOf (k + 20 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .rdx = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      ∀ r, r ≠ .rdx → reg st.data r = reg m r :=
  ctr_load hp ok20 rfl rfl (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The load after the first call** (57), into RAX. -/
theorem load57 (hp : Placed ParallelDrain.code k) (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 57)⟩ fun st ↦
      st.pc = Host.addrOf (k + 57 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      ∀ r, r ≠ .rax → reg st.data r = reg m r :=
  ctr_load hp ok57 rfl rfl (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The load after a later call** (93), into RAX. -/
theorem load93 (hp : Placed ParallelDrain.code k) (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 93)⟩ fun st ↦
      st.pc = Host.addrOf (k + 93 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      ∀ r, r ≠ .rax → reg st.data r = reg m r :=
  ctr_load hp ok93 rfl rfl (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The first `lock xadd`** (48). -/
theorem xadd48 (hp : Placed ParallelDrain.code k) (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 48)⟩ fun st ↦
      st.pc = Host.addrOf (k + 48 + 1) ∧ st.data.df = m.df ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg m r) ∧
      SameOutside m.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolCounter) 8) ∧ Kept m.dmem st.data.dmem ∧
      WordAt st.data.dmem (p + BitVec.ofNat 64 poolCounter) 8
        ((wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8 + (reg m .rsi).toNat) % 2 ^ 64) :=
  ctr_xadd hp ok48 rfl rfl (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **A later `lock xadd`** (84). -/
theorem xadd84 (hp : Placed ParallelDrain.code k) (hb : reg m .rbx = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 poolCounter) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 84)⟩ fun st ↦
      st.pc = Host.addrOf (k + 84 + 1) ∧ st.data.df = m.df ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8) ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg m r) ∧
      SameOutside m.dmem st.data.dmem (InRange (p + BitVec.ofNat 64 poolCounter) 8) ∧ Kept m.dmem st.data.dmem ∧
      WordAt st.data.dmem (p + BitVec.ofNat 64 poolCounter) 8
        ((wordOf m.dmem (p + BitVec.ofNat 64 poolCounter) 8 + (reg m .rsi).toNat) % 2 ^ 64) :=
  ctr_xadd hp ok84 rfl rfl (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

end

end

end ProverAsm.Threads.DrainWalk
