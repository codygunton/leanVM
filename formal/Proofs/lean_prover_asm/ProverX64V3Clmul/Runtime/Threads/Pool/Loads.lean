module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# A worker's loads of the pool's words, one step from any memory (threads, step 2)

The worker's loop reads the generation (offset 0: `movq (%r14), %r12` at directives 63, 191 and 207, in its spin and
after an exit) and the entry word (offset 256: `movq 256(%r14), %rax` at 195, before a join). Other threads write both
words, so each load is one step from whatever memory it finds, as `drain`'s counter loads are (`Drain/Counter.lean`):
`oneStep` checks it from `tWord o` (the word at offset `o` the only region, R14 `o` bytes below it).

- `word_load`: from any memory in which the word is data, the load gives the register the word and changes nothing
  else; `gen63`, `gen191`, `gen207`, `entry195`: its instances.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads.DrainWalk

@[expose] public section

/-- At a load of the pool's word at offset `o`: the word alone, R14 `o` bytes below it. -/
def tWord (o : Int) : SState := init [8] [(.r14, .ptr 0 (-o))]

/-- `tWord` with the word read-only: a walk from it checks that the load writes nothing. -/
def tWordRo (o : Int) : SState := initRo [0] [8] [(.r14, .ptr 0 (-o))]

end

set_option Elab.async false

sym_walk gen63W := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [64] 63 (tWord 0)
sym_walk gen191W := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [192] 191 (tWord 0)
sym_walk gen207W := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [208] 207 (tWord 0)
sym_walk entry195W := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [196] 195 (tWord 256)
sym_walk gen63R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [64] 63 (tWordRo 0)
sym_walk gen191R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [192] 191 (tWordRo 0)
sym_walk gen207R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [208] 207 (tWordRo 0)
sym_walk entry195R := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [196] 195 (tWordRo 256)

public section

theorem ok63 : oneStep Closure0Closure1Closure12.code 63 (tWord 0) gen63W.S0 = true := by decide +kernel
theorem ok191 : oneStep Closure0Closure1Closure12.code 191 (tWord 0) gen191W.S0 = true := by decide +kernel
theorem ok207 : oneStep Closure0Closure1Closure12.code 207 (tWord 0) gen207W.S0 = true := by decide +kernel
theorem ok195 : oneStep Closure0Closure1Closure12.code 195 (tWord 256) entry195W.S0 = true := by
  decide +kernel
theorem ok63R : oneStep Closure0Closure1Closure12.code 63 (tWordRo 0) gen63R.S0 = true := by decide +kernel
theorem ok191R : oneStep Closure0Closure1Closure12.code 191 (tWordRo 0) gen191R.S0 = true := by decide +kernel
theorem ok207R : oneStep Closure0Closure1Closure12.code 207 (tWordRo 0) gen207R.S0 = true := by decide +kernel
theorem ok195R : oneStep Closure0Closure1Closure12.code 195 (tWordRo 256) entry195R.S0 = true := by
  decide +kernel

variable [Host] {k : Nat} {m : MachineData} {p : BitVec 64}

/-- The word's environment is well formed and describes `m` from `tWord o`. -/
theorem envW_ok {o : Nat} (ho : o + 8 ≤ poolBytes) (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64)
    (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 o) 8) :
    (envC m (p + BitVec.ofNat 64 o)).WF ∧ Match (envC m (p + BitVec.ofNat 64 o)) (tWord o) m := by
  refine ⟨Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · unfold NoWrap poolBytes at *
    have : o < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    omega
  · show reg m .r14 = p + BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int))
    rw [hb, BitVec.add_assoc, hz, BitVec.add_zero]

/-- **A load of a pool word** (`S'` the walk's state after it, into `g`): from any memory in which the word is data,
it gives `g` the word and changes nothing else. -/
theorem word_load (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {o : Nat} (ho : o + 8 ≤ poolBytes)
    (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64)
    {g : Reg64} {S' : SState} (hj : oneStep Closure0Closure1Closure12.code j (tWord o) S' = true)
    (hg : S'.reg g = some (.load 0 0 8)) (hmem : S'.mem = [])
    (hrest : ∀ r, r ≠ g → S'.reg r = (tWord o).reg r) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 o) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data g = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 o) 8) ∧
      ∀ r, r ≠ g → reg st.data r = reg m r := by
  obtain ⟨hwf, hm⟩ := envW_ok ho hz hb hnw hmap
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((oneStep_sound hp hj hwf.toWFRo hm).post ?_)
  rintro st ⟨hs, hpc⟩
  refine ⟨hpc, hs.dmem_eq hwf hmem, hs.df, (hs.regs g _ hg).trans (envC_load hmap), fun r hr ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, (tWord o).reg r = some v := by cases r <;> exact ⟨_, rfl⟩
  exact (hs.regs r v ((hrest r hr).trans hv)).trans (hm.regs r v hv).symm

/-- **A load of a pool word writes nothing**: the walk from `tWordRo`, the word read-only, accepts it. -/
theorem word_nowr (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {o : Nat} (ho : o + 8 ≤ poolBytes)
    (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64) {S' : SState}
    (hj : oneStep Closure0Closure1Closure12.code j (tWordRo o) S' = true) (hb : reg m .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (p + BitVec.ofNat 64 o) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun _ ↦ True := by
  have hwf := (envW_ok ho hz hb hnw hmap).1
  have hwr : ({ Env.ofMachine m [(p + BitVec.ofNat 64 o, 8)] with roRegions := [0] } : Env).WFRo :=
    Env.wf_of_ro ⟨⟨hmap, hwf.noWrap 0 _ _ rfl⟩, trivial⟩ fun r _ _ _ _ _ hr _ hb _ ↦ by
      match r, hb with
      | 0, _ => exact absurd (List.mem_singleton_self 0) hr
      | _ + 1, hb => simp at hb
  have hm : Match { Env.ofMachine m [(p + BitVec.ofNat 64 o, 8)] with roRegions := [0] } (tWordRo o) m :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by
      show reg m .r14 = p + BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int))
      rw [hb, BitVec.add_assoc, hz, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun q hq ↦ ?_)
    ((oneStep_sound hp hj hwr hm).post fun _ _ ↦ trivial)
  obtain ⟨r, b, n, hr, hro, -⟩ := hq
  match r, hr with
  | 0, _ => exact hro (List.mem_singleton_self 0)
  | _ + 1, hr => simp at hr

/-- **A load of a pool word reads only that word** and writes nothing. -/
theorem word_rd (hp : Placed Closure0Closure1Closure12.code k) {j : Nat} {o : Nat} (ho : o + 8 ≤ poolBytes)
    (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64) {S' : SState}
    (hj : oneStep Closure0Closure1Closure12.code j (tWordRo o) S' = true) (hb : reg m .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (p + BitVec.ofNat 64 o) 8) :
    step1Acc (InRange (p + BitVec.ofNat 64 o) 8) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf (k + j)⟩
      fun _ ↦ True := by
  have hwf := (envW_ok ho hz hb hnw hmap).1
  have hwr : ({ Env.ofMachine m [(p + BitVec.ofNat 64 o, 8)] with roRegions := [0] } : Env).WFRo :=
    Env.wf_of_ro ⟨⟨hmap, hwf.noWrap 0 _ _ rfl⟩, trivial⟩ fun r _ _ _ _ _ hr _ hb _ ↦ by
      match r, hb with
      | 0, _ => exact absurd (List.mem_singleton_self 0) hr
      | _ + 1, hb => simp at hb
  have hm : Match { Env.ofMachine m [(p + BitVec.ofNat 64 o, 8)] with roRegions := [0] } (tWordRo o) m :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by
      show reg m .r14 = p + BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int))
      rw [hb, BitVec.add_assoc, hz, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    ((oneStep_sound hp hj hwr hm).post fun _ _ ↦ trivial)
  · obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hq
    match r, hr with
    | 0, hr =>
      simp at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ProverAsm.Runtime.LibcWitness.inRange_ofNat hi (by decide)
    | _ + 1, hr => simp at hr
  · obtain ⟨r, b, n, hr, hro, -⟩ := hq
    match r, hr with
    | 0, _ => exact hro (List.mem_singleton_self 0)
    | _ + 1, hr => simp at hr

/-- **The generation's load in the spin** (63), into R12. -/
theorem gen63 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 0) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 63)⟩ fun st ↦
      st.pc = Host.addrOf (k + 63 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok63 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The generation's load after a failed comparison** (191), into R12. -/
theorem gen191 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 0) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 191)⟩ fun st ↦
      st.pc = Host.addrOf (k + 191 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok191 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The generation's load after an exit** (207), into R12. -/
theorem gen207 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 0) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 207)⟩ fun st ↦
      st.pc = Host.addrOf (k + 207 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok207 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

/-- **The entry word's load before a join** (195), into RAX. -/
theorem entry195 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (p + BitVec.ofNat 64 256) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 195)⟩ fun st ↦
      st.pc = Host.addrOf (k + 195 + 1) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf m.dmem (p + BitVec.ofNat 64 256) 8) ∧
      ∀ r, r ≠ .rax → reg st.data r = reg m r :=
  word_load hp (by decide) (by decide) ok195 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmap

end

end ProverAsm.Threads.Pool
