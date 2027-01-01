module

public import ProverX64V3Clmul.Runtime.Threads.Start.TSegs
public import Elf.X64.Sym.AccFrame
public import ProverAsm.Runtime.X64.Hrk.Kit
public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
import all ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart

/-!
# The single accesses at the cuts (threads, a thread's start)

An access off the frame (the box, a thread-local word, the vtable) is walked alone, its bytes the only region
(`Start/ThreadStart.lean`). Its run changes no byte outside its write set (`eventually_keep`, from `step1Acc_frame`),
so the frame, the segments' region, carries across it as it is: a read-only access changes no byte at all.
`acc_one` is a one-step access walk as a run to its leaf with that frame; `box_read` the box's reads (`thread_start`
8, 36, 58, 59, 62), each setting one register from a word of the box and keeping the others.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

public section

section
variable [Host]

/-- **A confined run keeps every byte outside its write set**: each step does (`step1Acc_frame`). -/
theorem eventually_keep {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr Host.exe) Q s) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ Q st ∧ SameOutside s.data.dmem st.data.dmem Wr) s := by
  induction h with
  | done s hq => exact .done s ⟨hq, fun _ _ ↦ rfl⟩
  | step s mid hs _ ih =>
    exact .step s _ (step1Acc_frame hs) fun s' ⟨hm, hso⟩ ↦
      (ih s' hm).monoR fun _ ⟨hq, hso'⟩ ↦ ⟨hq, fun p hp ↦ (hso' p hp).trans (hso p hp)⟩

/-- **A one-step access walk** of `code` placed at `k`, from `i` to `i + 1` with no condition: a run to its leaf's
state, reading within `Rd`, writing within `Wr`, and changing no byte outside `Wr`. -/
theorem acc_one {code : List Directive} {jt : List (Nat × Nat)} {k i : Nat} {S S' : SState} {env : Env}
    {Rd Wr : BitVec 64 → Prop} (hp : Placed code k)
    (hw : run code jt [i + 1] i S = some [⟨[], S', .at (i + 1)⟩]) (hwf : env.WFRo)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ j < n,
      Rd (b + BitVec.ofNat 64 j))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ j < n,
      Wr (b + BitVec.ofNat 64 j))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hm : Match env S u.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧ Match env S' st.data ∧
      SameOutside u.data.dmem st.data.dmem Wr) u :=
  (eventually_keep (walk_thenAcc (R := fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧ Match env S' st.data)
    hp hw hwf ⟨trivial, trivial⟩ hRd hWr hpc hm
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done st ⟨hq, hs⟩, trivial⟩)).monoR fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩

/-- `eventually_keep` for a run whose steps carry a place `Ok`. -/
theorem eventually_keepOk {Rd Wr : BitVec 64 → Prop} {Ok : Int64 → Prop} {Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) Q s) :
    Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc)
      (fun st ↦ Q st ∧ SameOutside s.data.dmem st.data.dmem Wr) s := by
  induction h with
  | done s hq => exact .done s ⟨hq, fun _ _ ↦ rfl⟩
  | step s mid hs _ ih =>
    exact .step s _ ⟨step1Acc_frame hs.1, hs.2⟩ fun s' ⟨hm, hso⟩ ↦
      (ih s' hm).monoR fun _ ⟨hq, hso'⟩ ↦ ⟨hq, fun p hp ↦ (hso' p hp).trans (hso p hp)⟩

/-- **`acc_one` whose step carries a place `Ok`**: the walk's cuts `cuts` (not holding `i`) make every directive it
passes, not a cut, a place of `Ok` (`walkOk`). -/
theorem acc_oneOk {Ok : Int64 → Prop} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat}
    {S S' : SState} {env : Env} {Rd Wr : BitVec 64 → Prop} (hp : Placed code k)
    (hw : run code jt cuts i S = some [⟨[], S', .at (i + 1)⟩]) (hwf : env.WFRo)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ j < n,
      Rd (b + BitVec.ofNat 64 j))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ j < n,
      Wr (b + BitVec.ofNat 64 j))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hm : Match env S u.data)
    (hok : ∀ j, j ∉ cuts → j < code.length → Ok (Host.addrOf (k + j))) (hi : i ∉ cuts) :
    Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) (fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧
      Match env S' st.data ∧ SameOutside u.data.dmem st.data.dmem Wr) u :=
  (eventually_keepOk (walkOk (C := (· ∉ cuts))
    (Q := fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧ Match env S' st.data) hp hw hwf hRd hWr hpc hm
    ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq⟩ ↦ .done st ⟨hq, hs⟩, trivial⟩
    (fun _ h ↦ h) hok hi)).monoR fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩

omit [Host] in
/-- An address outside the `n` bytes at `b` is outside a one-region environment's region. -/
theorem outside_one {b q : BitVec 64} {n : Nat} (h : ¬ InRange b n q) :
    ¬ (b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + n) := by
  rintro ⟨h1, h2⟩
  apply h
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h1)]
  omega

/-- A read-only region alone: the `n` bytes at `b`. -/
abbrev envR (b : BitVec 64) (n : Nat) (u : MachineData) : Env :=
  { Env.ofMachine u [(b, n)] (fun _ ↦ 0) 0 with roRegions := [0] }

omit [Host] in
theorem envR_wf {b : BitVec 64} {n : Nat} {u : MachineData} (hf : Mapped u.dmem b n) (hnw : NoWrap b n) :
    (envR b n u).WFRo :=
  Env.wf_of_ro ⟨⟨hf, hnw⟩, trivial⟩ fun r _ _ _ _ _ hro _ hb _ ↦ by
    match r, hb with
    | 0, _ => exact absurd (List.mem_singleton_self 0) hro
    | _ + 1, hb => simp at hb

omit [Host] in
theorem envR_in {b : BitVec 64} {n : Nat} {u : MachineData} (hn : n ≤ 2 ^ 64) :
    ∀ (r : Nat) (b' : BitVec 64) (n' : Nat), (envR b n u).regions[r]? = some (b', n') → ∀ j < n',
      InRange b n (b' + BitVec.ofNat 64 j) := by
  intro r b' n' hb j hj
  match r, hb with
  | 0, hb => cases hb; exact inRange_ofNat hj hn
  | _ + 1, hb => simp at hb

omit [Host] in
theorem envR_ro {b : BitVec 64} {n : Nat} {u : MachineData} {Wr : BitVec 64 → Prop} :
    ∀ (r : Nat) (b' : BitVec 64) (n' : Nat), (envR b n u).regions[r]? = some (b', n') →
      r ∉ (envR b n u).roRegions → ∀ j < n', Wr (b' + BitVec.ofNat 64 j) := by
  intro r b' n' hb hro
  match r, hb with
  | 0, _ => exact absurd (List.mem_singleton_self 0) hro
  | _ + 1, hb => simp at hb

/-- A load of the region's `m` bytes at its place `off` is their word. -/
theorem load_envR {b : BitVec 64} {n : Nat} {u : MachineData} (hf : Mapped u.dmem b n) {off m : Nat}
    (h : off + m ≤ n) :
    (Sym.load 0 off m).eval (envR b n u) = BitVec.ofNat 64 (wordOf u.dmem (b + BitVec.ofNat 64 off) m) :=
  Hrk.load_eval rfl ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf (off + i) (by omega), rfl⟩

/-- The state at a read of the region through `rb`, which holds the region's base plus `po`. -/
theorem match_envR {b : BitVec 64} {n : Nat} {u : MachineData} {rb : Reg64} {po : Int}
    (h : reg u rb = b + BitVec.ofInt 64 po) :
    Match (envR b n u) ({ init [n] [(rb, .ptr 0 po)] with roRegions := [0] }) u :=
  match_ofMachine_ro ⟨rfl, trivial⟩ ⟨h, trivial⟩ trivial trivial trivial

/-- **A read of a word of a read-only region through `rb`** (a one-step walk from `i`, `rb` the region's base plus
`po`): the word at `off` in `rd`, every other register and the direction flag kept, no byte changed. -/
theorem reg_read {code : List Directive} {jt : List (Nat × Nat)} {k i : Nat} {n : Nat} {rb rd : Reg64}
    {S' : SState} {off : Nat} {po : Int} (hp : Placed code k)
    (hw : run code jt [i + 1] i ({ init [n] [(rb, .ptr 0 po)] with roRegions := [0] }) =
      some [⟨[], S', .at (i + 1)⟩])
    (hd : S'.reg rd = some (.load 0 off 8)) (hoff : off + 8 ≤ n) (hb : S'.reg rb = some (.ptr 0 po))
    (hrest : ∀ r, r ≠ rd → r ≠ rb → S'.reg r = some (.reg r)) {u : MachineState} {b : BitVec 64}
    (hpc : u.pc = Host.addrOf (k + i)) (hrb : reg u.data rb = b + BitVec.ofInt 64 po) (hf : Mapped u.data.dmem b n)
    (hnw : NoWrap b n) :
    Eventually (step1Acc (InRange b n) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧
      reg st.data rd = BitVec.ofNat 64 (wordOf u.data.dmem (b + BitVec.ofNat 64 off) 8) ∧
      (∀ r, r ≠ rd → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (acc_one hp hw (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc (match_envR hrb)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', (hs.regs rd _ hd).trans (load_envR hf hoff), fun r hr ↦ by
      by_cases hrb' : r = rb
      · subst hrb'
        exact (hs.regs r _ hb).trans hrb.symm
      · exact hs.regs r _ (hrest r hr hrb'), hs.df, fun q ↦ hso q id⟩

omit [Host] in
/-- A register holding the base itself. -/
theorem base0 {u : MachineData} {r : Reg64} {b : BitVec 64} (h : reg u r = b) : reg u r = b + BitVec.ofInt 64 0 := by
  rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

omit [Host] in
private theorem wordOf_lt' (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt' d a n
    have hb : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 255 :=
      Nat.lt_succ_iff.mp (((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt : _ < 256)
    have e : wordOf d a (n + 1) = wordOf d a n + ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := by
      simp only [wordOf, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [e, Nat.pow_succ]
    have := Nat.mul_le_mul_right (256 ^ n) hb
    omega

omit [Host] in
/-- A word of 8 bytes fits in 64 bits. -/
theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := wordOf_lt' d a 8

/-- **A one-step walk on one writable region**, the `n` bytes at `a` (`envF a n`): a run to its leaf's state, reading
and writing only the region. -/
theorem w_one {code : List Directive} {jt : List (Nat × Nat)} {k i : Nat} {S S' : SState} {n : Nat}
    {a : BitVec 64} (hp : Placed code k) (hw : run code jt [i + 1] i S = some [⟨[], S', .at (i + 1)⟩])
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem a n) (hnw : NoWrap a n)
    (hm : Match (envF a n u.data 0) S u.data) :
    Eventually (step1Acc (InRange a n) (InRange a n) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧
      Match (envF a n u.data 0) S' st.data ∧ SameOutside u.data.dmem st.data.dmem (InRange a n)) u :=
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  acc_one hp hw (envF_wf hf hnw 0).toWFRo (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc hm

/-- **`w_one` whose step carries a place `Ok`** (`acc_oneOk`). -/
theorem w_oneOk {Ok : Int64 → Prop} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat}
    {S S' : SState} {n : Nat} {a : BitVec 64} (hp : Placed code k)
    (hw : run code jt cuts i S = some [⟨[], S', .at (i + 1)⟩])
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem a n) (hnw : NoWrap a n)
    (hm : Match (envF a n u.data 0) S u.data)
    (hok : ∀ j, j ∉ cuts → j < code.length → Ok (Host.addrOf (k + j))) (hi : i ∉ cuts) :
    Eventually (fun s P ↦ step1Acc (InRange a n) (InRange a n) Host.exe s P ∧ Ok s.pc)
      (fun st ↦ st.pc = Host.addrOf (k + (i + 1)) ∧ Match (envF a n u.data 0) S' st.data ∧
        SameOutside u.data.dmem st.data.dmem (InRange a n)) u :=
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  acc_oneOk hp hw (envF_wf hf hnw 0).toWFRo (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc hm hok hi

/-- A leaf that wrote nothing in its one region changed no byte. -/
theorem same_of_nowr {S' : SState} {n : Nat} {a : BitVec 64} {u st : MachineData} (hmem : S'.mem = [])
    (hs : Match (envF a n u 0) S' st) (hso : SameOutside u.dmem st.dmem (InRange a n)) :
    ∀ q, st.dmem.get? q = u.dmem.get? q := fun q ↦ by
  by_cases hq : InRange a n q
  · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
    rw [he, hs.mem 0 a n rfl _ hlt, hmem]
    rfl
  · exact hso q hq

/-- A leaf that wrote the register `r`'s 8 bytes at its region's base: the word there is `r`'s at the start, and no
other byte changed. -/
theorem word_of_wr {S' : SState} {a : BitVec 64} {u st : MachineData} {r : Reg64}
    (hmem : S'.mem = [⟨0, 0, 8, .reg r⟩]) (hs : Match (envF a 8 u 0) S' st) :
    WordAt st.dmem a 8 (reg u r).toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [hs.mem 0 a 8 rfl i hi, hmem]
    simp [memByte, findWrite, hi, Sym.eval, Env.ofMachine, NativeRustcX64.reg]

/-- A leaf that wrote `v` over its one 8-byte region: the word there is `v`'s value. -/
theorem word_of_wrv {S' : SState} {a : BitVec 64} {u st : MachineData} {v : Sym}
    (hmem : S'.mem = [⟨0, 0, 8, v⟩]) (hs : Match (envF a 8 u 0) S' st) :
    WordAt st.dmem a 8 (v.eval (envF a 8 u 0)).toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [hs.mem 0 a 8 rfl i hi, hmem]
    simp [memByte, findWrite, hi]

/-- The state at a thread-local access: the region's base is RAX plus the `@DTPOFF` label `l`. -/
theorem match_tls {n : Nat} {l : Label} {u : MachineData} {a : BitVec 64} (h : reg u .rax + addrOf l = a) :
    Match (envF a n u 0) (ThreadStart.tTls l n) u :=
  match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
    show reg u .rax + addrOf l = a + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩

/-- The state at a store through RAX: its word alone, at RAX. -/
theorem match_at {u : MachineData} {a : BitVec 64} (h : reg u .rax = a) :
    Match (envF a 8 u 0) ThreadStart.tAt u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg u .rax = a + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial

end

namespace ThreadStart

open ProverX64V3Clmul.Runtime

variable [Host] {k : Nat} (hp : Placed ThreadStart.code k)
include hp

/-- **The box's reads** (`thread_start` 8, 36, 58, 59, 62): the handle into R15 (8, through RDI; 36, through RBX),
the closure's data into R14 (58), its vtable into R12 (59), the handle into RDI (62), each reading the box's 24 bytes
only and changing no byte. -/
theorem box8_run {u : MachineState} {box : BitVec 64} (hpc : u.pc = Host.addrOf (k + 8))
    (hrb : reg u.data .rdi = box) (hf : Mapped u.data.dmem box 24) (hnw : NoWrap box 24) :
    Eventually (step1Acc (InRange box 24) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 9) ∧
      reg st.data .r15 = BitVec.ofNat 64 (wordOf u.data.dmem (box + BitVec.ofNat 64 0) 8) ∧
      (∀ r, r ≠ .r15 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp box8 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw

theorem box36_run {u : MachineState} {box : BitVec 64} (hpc : u.pc = Host.addrOf (k + 36))
    (hrb : reg u.data .rbx = box) (hf : Mapped u.data.dmem box 24) (hnw : NoWrap box 24) :
    Eventually (step1Acc (InRange box 24) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 37) ∧
      reg st.data .r15 = BitVec.ofNat 64 (wordOf u.data.dmem (box + BitVec.ofNat 64 0) 8) ∧
      (∀ r, r ≠ .r15 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp box36 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw

theorem box58_run {u : MachineState} {box : BitVec 64} (hpc : u.pc = Host.addrOf (k + 58))
    (hrb : reg u.data .rbx = box) (hf : Mapped u.data.dmem box 24) (hnw : NoWrap box 24) :
    Eventually (step1Acc (InRange box 24) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 59) ∧
      reg st.data .r14 = BitVec.ofNat 64 (wordOf u.data.dmem (box + BitVec.ofNat 64 8) 8) ∧
      (∀ r, r ≠ .r14 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp box58 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw

theorem box59_run {u : MachineState} {box : BitVec 64} (hpc : u.pc = Host.addrOf (k + 59))
    (hrb : reg u.data .rbx = box) (hf : Mapped u.data.dmem box 24) (hnw : NoWrap box 24) :
    Eventually (step1Acc (InRange box 24) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 60) ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf u.data.dmem (box + BitVec.ofNat 64 16) 8) ∧
      (∀ r, r ≠ .r12 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp box59 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw

theorem box62_run {u : MachineState} {box : BitVec 64} (hpc : u.pc = Host.addrOf (k + 62))
    (hrb : reg u.data .rbx = box) (hf : Mapped u.data.dmem box 24) (hnw : NoWrap box 24) :
    Eventually (step1Acc (InRange box 24) (fun _ ↦ False) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 63) ∧
      reg st.data .rdi = BitVec.ofNat 64 (wordOf u.data.dmem (box + BitVec.ofNat 64 0) 8) ∧
      (∀ r, r ≠ .rdi → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp box62 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw

omit hp [Host] in
/-- R15 the handle `tp` is the read-only region's base `tp + 16` less 16. -/
theorem arc_base {u : MachineData} {tp : BitVec 64} (h : reg u .r15 = tp) :
    reg u .r15 = tp + 16#64 + BitVec.ofInt 64 (-16) := by
  rw [h, show BitVec.ofInt 64 (-16) = -16#64 by decide]
  bv_omega

/-- **The handle's words that never change** (`thread_start` 19, 37, 40, R15 the handle `tp`): its id into RCX, its
name into RSI, the name's length into RAX, each reading only the 24 bytes at `tp + 16` (`StartKept`'s) and changing
no byte. -/
theorem id19_run {u : MachineState} {tp : BitVec 64} (hpc : u.pc = Host.addrOf (k + 19))
    (hrb : reg u.data .r15 = tp) (hf : Mapped u.data.dmem (tp + 16#64) 24) (hnw : NoWrap (tp + 16#64) 24) :
    Eventually (step1Acc (InRange (tp + 16#64) 24) (fun _ ↦ False) Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + 20) ∧
      reg st.data .rcx = BitVec.ofNat 64 (wordOf u.data.dmem (tp + 16#64 + BitVec.ofNat 64 0) 8) ∧
      (∀ r, r ≠ .rcx → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp idRo19 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (arc_base hrb) hf hnw

theorem name37_run {u : MachineState} {tp : BitVec 64} (hpc : u.pc = Host.addrOf (k + 37))
    (hrb : reg u.data .r15 = tp) (hf : Mapped u.data.dmem (tp + 16#64) 24) (hnw : NoWrap (tp + 16#64) 24) :
    Eventually (step1Acc (InRange (tp + 16#64) 24) (fun _ ↦ False) Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + 38) ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf u.data.dmem (tp + 16#64 + BitVec.ofNat 64 8) 8) ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp nameRo37 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (arc_base hrb) hf hnw

theorem len40_run {u : MachineState} {tp : BitVec 64} (hpc : u.pc = Host.addrOf (k + 40))
    (hrb : reg u.data .r15 = tp) (hf : Mapped u.data.dmem (tp + 16#64) 24) (hnw : NoWrap (tp + 16#64) 24) :
    Eventually (step1Acc (InRange (tp + 16#64) 24) (fun _ ↦ False) Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + 41) ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem (tp + 16#64 + BitVec.ofNat 64 16) 8) ∧
      (∀ r, r ≠ .rax → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp lenRo40 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (arc_base hrb) hf hnw

/-- **`CURRENT`'s test** (15, `cmpq $0` of the word at RAX plus its `@DTPOFF`): ZF set where it is `0`, every register
kept, no byte changed. -/
theorem tls15_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 15))
    (ha : reg u.data .rax + addrOf currentDtpoffLabel = a) (hf : Mapped u.data.dmem a 8) (hnw : NoWrap a 8) :
    Eventually (step1Acc (InRange a 8) (InRange a 8) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 16) ∧
      st.data.status.zf = decide (wordOf u.data.dmem a 8 = 0) ∧ (∀ r, reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_one hp tls15 hpc hf hnw (match_tls ha)).monoR fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      rw [hs.flags.2.1 _ rfl]
      have h := load_frame (ret := 0) hf (off := 0) (m := 8) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      simp only [SBool.eval, CmpOp.apply]
      rw [h]
      simp only [low, Sym.eval, Bool.beq_eq_decide_eq, decide_eq_decide]
      exact ⟨fun h0 ↦ by
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        have hw := wordOf_lt8 u.data.dmem a
        omega, fun h0 ↦ by rw [h0]⟩,
    fun r ↦ hs.regs r (.reg r) (by cases r <;> rfl), hs.df, same_of_nowr rfl hs hso⟩

/-- **`ID`'s load** (18, the word at RAX plus its `@DTPOFF` into RDX): every other register kept, no byte changed. -/
theorem tls18_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 18))
    (ha : reg u.data .rax + addrOf idDtpoffLabel = a) (hf : Mapped u.data.dmem a 8) (hnw : NoWrap a 8) :
    Eventually (step1Acc (InRange a 8) (InRange a 8) Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 19) ∧
      reg st.data .rdx = BitVec.ofNat 64 (wordOf u.data.dmem a 8) ∧ (∀ r, r ≠ .rdx → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_one hp tls18 hpc hf hnw (match_tls ha)).monoR fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      have h := load_frame (ret := 0) hf (off := 0) (m := 8) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact (hs.regs .rdx _ rfl).trans h,
    fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df, same_of_nowr rfl hs hso⟩

/-- **`CURRENT`'s store** (35, R15 into the word at RAX): the word is R15, every register but RAX kept (RAX the
word's address), no other byte changed. -/
theorem cur35_run {u : MachineState} (hpc : u.pc = Host.addrOf (k + 35)) (hf : Mapped u.data.dmem (reg u.data .rax) 8)
    (hnw : NoWrap (reg u.data .rax) 8) :
    Eventually (step1Acc (InRange (reg u.data .rax) 8) (InRange (reg u.data .rax) 8) Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + 36) ∧ WordAt st.data.dmem (reg u.data .rax) 8 (reg u.data .r15).toNat ∧
      (∀ r, reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      SameOutside u.data.dmem st.data.dmem (InRange (reg u.data .rax) 8)) u :=
  (w_one hp cur35 hpc hf hnw (match_at rfl)).monoR fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', word_of_wr rfl hs,
    fun r ↦ by
      by_cases hr : r = .rax
      · subst hr; exact (hs.regs .rax _ rfl).trans (by show reg u.data .rax + BitVec.ofInt 64 0 = _; simp)
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df, hso⟩

/-- **The id's store** (85, RCX into the word at RAX): the word is RCX, every register kept, no other byte changed. -/
theorem id85_run {u : MachineState} (hpc : u.pc = Host.addrOf (k + 85)) (hf : Mapped u.data.dmem (reg u.data .rax) 8)
    (hnw : NoWrap (reg u.data .rax) 8) :
    Eventually (step1Acc (InRange (reg u.data .rax) 8) (InRange (reg u.data .rax) 8) Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + 86) ∧ WordAt st.data.dmem (reg u.data .rax) 8 (reg u.data .rcx).toNat ∧
      (∀ r, reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      SameOutside u.data.dmem st.data.dmem (InRange (reg u.data .rax) 8)) u :=
  (w_one hp id85 hpc hf hnw (match_at rfl)).monoR fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', word_of_wr rfl hs,
    fun r ↦ by
      by_cases hr : r = .rax
      · subst hr; exact (hs.regs .rax _ rfl).trans (by show reg u.data .rax + BitVec.ofInt 64 0 = _; simp)
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df, hso⟩

/-- The state after `thread_start`'s instruction at `j` from `S`, as `stepD` gives it (what `oneStep` checks). -/
def tNext (j : Nat) (S : SState) : SState :=
  match ThreadStart.code[j]? with
  | some d => match stepD d S with
    | some (S', _) => S'
    | none => S
  | none => S

omit hp in
theorem match_dtors {m : MachineData} : Match (envR (addrOf dtorsLabel) 8 m) tDtors m :=
  match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial

/-- **`DTORS`' load** (24, 86) as ONE step from any memory `m` where it is mapped: RDI its word in `m`, every other
register and the direction flag kept, no byte changed. A step from whatever view, for `DTORS` is not kept. -/
theorem dtors_step {j : Nat} (hj : j = 24 ∨ j = 86) {m : MachineData}
    (hf : Mapped m.dmem (addrOf dtorsLabel) 8) (hnw : NoWrap (addrOf dtorsLabel) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧
      reg st.data .rdi = BitVec.ofNat 64 (wordOf m.dmem (addrOf dtorsLabel) 8) ∧
      (∀ r, r ≠ .rdi → reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      ∀ q, st.data.dmem.get? q = m.dmem.get? q := by
  have hone : DrainWalk.oneStep ThreadStart.code j tDtors (tNext j tDtors) = true ∧
      (tNext j tDtors).reg .rdi = some (.load 0 0 8) ∧ (tNext j tDtors).mem = [] ∧
      ∀ r, r ≠ .rdi → (tNext j tDtors).reg r = some (.reg r) := by
    rcases hj with rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
  obtain ⟨hj1, hd, hmem, hrest⟩ := hone
  have h0 := load_envR hf (off := 0) (m := 8) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial)
    (Env.wr_sub (env := envR (addrOf dtorsLabel) 8 m) (Wr := fun _ ↦ False)
      (envR_ro (b := addrOf dtorsLabel) (n := 8) (u := m) (Wr := fun _ ↦ False)))
    (Kraken.Effects.AllAcc.post (fun st ⟨hs, hpc⟩ ↦ ?_)
      (DrainWalk.oneStep_sound hp hj1 (envR_wf hf hnw) match_dtors))
  refine ⟨hpc, (hs.regs .rdi _ hd).trans h0, fun r hr ↦ hs.regs r (.reg r) (hrest r hr), hs.df, fun q ↦ ?_⟩
  by_cases hq : InRange (addrOf dtorsLabel) 8 q
  · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
    rw [he, hs.mem 0 _ 8 rfl _ hlt, hmem]
    rfl
  · exact hs.outside q fun r b n hb ↦ by
      match r, hb with
      | 0, hb => cases hb; exact outside_one hq
      | _ + 1, hb => simp at hb

/-- At the count's `lock incq` and `lock decq` (9, 60, through R15): its 8 bytes alone. -/
def tCnt : SState := init [8] [(.r15, .ptr 0 0)]

omit hp in
theorem match_cnt {m : MachineData} {tp : BitVec 64} (h : reg m .r15 = tp) : Match (envF tp 8 m 0) tCnt m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨base0 h, trivial⟩ trivial trivial trivial

/-- **The count's `lock incq` and `lock decq`** (9: `v` the word plus one; 60: less one) as ONE step from any memory
`m` where the count at `tp` (R15) is mapped: the count is `v`'s value, no other byte changed, the registers and the
direction flag kept, the flags as the step's state gives them (`tNext j tCnt`). A step from whatever view, for the
count is not kept. -/
theorem cnt_step {j : Nat} {v : Sym}
    (hj : (j = 9 ∧ v = .bin .add .W64 (.load 0 0 8) (.lit 1)) ∨ (j = 60 ∧ v = .bin .sub .W64 (.load 0 0 8) (.lit 1)))
    {m : MachineData} {tp : BitVec 64} (h15 : reg m .r15 = tp) (hf : Mapped m.dmem tp 8) (hnw : NoWrap tp 8) :
    step1Acc (fun _ ↦ True) (InRange tp 8) Host.exe ⟨m, Host.addrOf (k + j)⟩ fun st ↦
      st.pc = Host.addrOf (k + j + 1) ∧ WordAt st.data.dmem tp 8 (v.eval (envF tp 8 m 0)).toNat ∧
      SameOutside m.dmem st.data.dmem (InRange tp 8) ∧ (∀ r, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      FlagsOk (envF tp 8 m 0) (tNext j tCnt).flags st.data.status := by
  have hone : DrainWalk.oneStep ThreadStart.code j tCnt (tNext j tCnt) = true ∧
      (tNext j tCnt).mem = [⟨0, 0, 8, v⟩] ∧ (tNext j tCnt).reg .r15 = some (.ptr 0 0) ∧
      ∀ r, r ≠ .r15 → (tNext j tCnt).reg r = some (.reg r) := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
  obtain ⟨hj1, hmem, h15', hrest⟩ := hone
  have hn : (8 : Nat) ≤ 2 ^ 64 := by decide
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial)
    (Env.wr_sub (env := envF tp 8 m 0) (Wr := InRange tp 8) fun r b n h _ ↦ envF_in hn r b n h)
    (Kraken.Effects.AllAcc.post (fun st ⟨hs, hpc⟩ ↦ ?_)
      (DrainWalk.oneStep_sound hp hj1 (envF_wf hf hnw 0).toWFRo (match_cnt h15)))
  refine ⟨hpc, word_of_wrv hmem hs, fun q hq ↦ ?_, fun r ↦ ?_, hs.df, hs.flags⟩
  · exact hs.outside q fun r b n hb ↦ by
      match r, hb with
      | 0, hb => cases hb; exact outside_one hq
      | _ + 1, hb => simp at hb
  · by_cases hr : r = .r15
    · subst hr; exact (hs.regs _ _ h15').trans (base0 h15).symm
    · exact hs.regs r (.reg r) (hrest r hr)

end ThreadStart

end

end ProverAsm.Threads.Start
