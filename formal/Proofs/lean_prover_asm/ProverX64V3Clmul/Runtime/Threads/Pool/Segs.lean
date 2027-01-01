module

public import ProverX64V3Clmul.Runtime.Threads.Pool.Walks
public import ProverAsm.Runtime.X64.Drain.Steps
public import Elf.X64.Sym.WalkAcc
public import ProverX64V3Clmul.Runtime.Threads.WalkLib
import all ProverX64V3Clmul.Runtime.Threads.Pool.Walks

/-!
# The segments of a worker's loop between the pool's words (threads, step 2)

The walks of `Pool/Walks.lean` as runs whose every step reads and writes only the worker's frame (`WAcc`): the 72
bytes of its locals at the loop's RSP `sp` and the 8 bytes below, where the call of `drain` pushes its return
address. So each segment is a step of the thread model whatever the other threads write elsewhere
(`Lift.eventually_stepAt`), and none of its steps touches a word of the pool.

A worker stands at a place `j` of its loop (`WAt`) with its RSP at `sp`, R14 the pool and its frame data. Each
segment goes from one place to the next:

- `spin55_run`: from the spin's head to the generation's load (63);
- `spin64_run`: from after it to the entry word's load (195), back to 63, or to the parking (69);
- `spin66_run`: from the spin's count check (66), where the parking path comes back, to 63 or 69;
- `seen192_run`, `seen208_run`: from after the loads at 191 and 207 to the spin's head or to 195;
- `try196_run`: from after the entry word's load to 191, or to the join (201) with RCX one more than RAX and RAX
  below `2^63` (`AtJoin`);
- `after202_run`: from after the join to 191, to the join again, or into `drain` (`AtDrain`: its return address the
  exit, 205, its argument the pool, RSP 8 below `sp`);
- `after202_zf`: the same by the join's outcome: ZF set into `drain`, ZF clear to 191 or the join;
- `back206_run`: from after the exit to the load at 207.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- The base of a worker's frame: 8 bytes below its loop's RSP `sp`. -/
abbrev wframe (sp : BitVec 64) : BitVec 64 := sp - 8#64

/-- A step of the worker's loop that reads and writes only its frame. -/
abbrev WAcc [Host] (sp : BitVec 64) : MachineState → (MachineState → Prop) → Prop :=
  step1AccP (InRange (wframe sp) 80) (InRange (wframe sp) 80)

/-- The walks' environment: the worker's frame alone. -/
abbrev envW (sp : BitVec 64) (u : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine u [(wframe sp, 80)] (fun _ ↦ 0) ret

/-- **Worker of the loop at `k` at its place `j`**: RSP its loop's `sp`, R14 the pool `p`, its frame data. -/
structure WAt [Host] (k : Nat) (sp p : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = sp
  r14 : reg st.data .r14 = p
  mapped : Mapped st.data.dmem (wframe sp) 80

/-- **At the join** (201): RCX is RAX plus one, RAX below `2^63` (the loop's `js` at 199 not taken). -/
def AtJoin [Host] (k : Nat) (sp p : BitVec 64) (st : MachineState) : Prop :=
  WAt k sp p 201 st ∧ (reg st.data .rcx).toNat = (reg st.data .rax).toNat + 1 ∧ (reg st.data .rax).toNat < 2 ^ 63

/-- **At `drain`'s entry from the loop**: the return address the exit (205), RSP 8 below `sp`, RDI and R14 the pool. -/
def AtDrain [Host] (k : Nat) (sp p : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Kraken.label! "_RNvCsbEINLP2WzYj_8parallel5drain" ∧ retOf st.data = Host.addrOf (k + 205) ∧
    rspOf st.data = sp - 8#64 ∧ reg st.data .rdi = p ∧ reg st.data .r14 = p ∧ Mapped st.data.dmem (wframe sp) 80

end

public section

section
variable [Host] {k : Nat} {sp p : BitVec 64}

omit [Host] in
theorem envW_wf {u : MachineData} (hf : Mapped u.dmem (wframe sp) 80) (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
    (ret : BitVec 64) : (envW sp u ret).WF :=
  Env.wf_of ⟨⟨hf, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)

omit [Host] in
theorem envW_in {u : MachineData} {ret : BitVec 64} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envW sp u ret).regions[r]? = some (b, n) → ∀ i < n,
      InRange (wframe sp) 80 (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  match r, hb with
  | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
  | _ + 1, hb => simp at hb

theorem envW_match {u : MachineData} (h : rspOf u = sp) (ret : BitVec 64) : Match (envW sp u ret) tW u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = sp - 8#64 + BitVec.ofInt 64 8
    rw [h, show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial

/-- **A walk on the worker's frame alone**, from its place `i`. -/
theorem wwalk (hp : Placed Closure0Closure1Closure12.code k) {cuts : List Nat} {i : Nat} {lv : List Leaf}
    (hw : run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cuts i tW = some lv)
    (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState} (hu : WAt k sp p i u) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envW sp u.data ret) k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envW sp u.data ret) k st → Eventually (WAcc sp) Q st) lv) :
    Eventually (WAcc sp) Q u :=
  walk_thenP hp hw (envW_wf hu.mapped hnw ret).toWFRo hret envW_in (fun r b n h _ ↦ envW_in r b n h) hu.pc
    (envW_match hu.rsp ret) cont

/-- **A leaf of a walk is a place**: RSP and R14 as at the start, the frame data. -/
theorem leaf_wat (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState} {i : Nat} (hu : WAt k sp p i u)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envW sp u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (h14 : S.reg .r14 = some (.reg .r14)) {j : Nat}
    (hpc : st.pc = Host.addrOf (k + j)) : WAt k sp p j st where
  pc := hpc
  rsp := by
    refine (hs.regs .rsp _ hsp).trans ?_
    show sp - 8#64 + BitVec.ofInt 64 8 = sp
    rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]
  r14 := (hs.regs .r14 _ h14).trans hu.r14
  mapped := fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw ret).toWFRo _ (hu.mapped n hn)

/-- **A leaf at the join**: RCX is RAX plus one, RAX as at the start, its sign bit clear. -/
theorem leaf_join (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState} {i : Nat} (hu : WAt k sp p i u)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envW sp u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (h14 : S.reg .r14 = some (.reg .r14))
    (hax : S.reg .rax = some (.reg .rax)) (hcx : S.reg .rcx = some (.bin .add .W64 (.reg .rax) (.lit 1)))
    (hc : (SBool.msb .W64 (.bin .and .W64 (.reg .rax) (.reg .rax))).eval (envW sp u.data ret) = false)
    (hpc : st.pc = Host.addrOf (k + 201)) : AtJoin k sp p st := by
  have ea : reg st.data .rax = reg u.data .rax := hs.regs .rax _ hax
  have ec : reg st.data .rcx = reg u.data .rax + 1#64 := hs.regs .rcx _ hcx
  have hand : BinOp.and.apply .W64 (u.data.regs.get64 .rax) (u.data.regs.get64 .rax) = u.data.regs.get64 .rax := by
    simp [BinOp.apply]
  have hlt : (reg u.data .rax).toNat < 2 ^ 63 := by
    simp only [SBool.eval, Sym.eval] at hc
    have := BitVec.msb_eq_false_iff_two_mul_lt.mp (by simpa using hc)
    rw [hand] at this
    show (u.data.regs.get64 .rax).toNat < 2 ^ 63
    omega
  refine ⟨leaf_wat hnw hu hs hsp h14 hpc, ?_, by rw [ea]; exact hlt⟩
  rw [ec, ea, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## The runs -/

variable (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **From the spin's head to the generation's load** (63). -/
theorem spin55_run {u : MachineState} (hu : WAt k sp p 55 u) : Eventually (WAcc sp) (WAt k sp p 63) u :=
  wwalk (ret := 0) hp spin55 hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_wat hnw hu hs rfl rfl hq), trivial⟩

/-- **After the generation's load** (64): to the entry word's load (195), the load again (63), or the parking (69). -/
theorem spin64_run {u : MachineState} (hu : WAt k sp p 64 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 195 st ∨ WAt k sp p 63 st ∨ WAt k sp p 69 st) u :=
  wwalk (ret := 0) hp spin64 hnw hu ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (.inl (leaf_wat hnw hu hs rfl rfl hq))),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (.inr (leaf_wat hnw hu hs rfl rfl hq))), trivial⟩

/-- **From the spin's count check** (66, where the parking path comes back): to the generation's load or the
parking. -/
theorem spin66_run {u : MachineState} (hu : WAt k sp p 66 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 63 st ∨ WAt k sp p 69 st) u :=
  wwalk (ret := 0) hp spin66 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the generation's load at 191**: to the spin's head or the entry word's load. -/
theorem seen192_run {u : MachineState} (hu : WAt k sp p 192 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 55 st ∨ WAt k sp p 195 st) u :=
  wwalk (ret := 0) hp seen192 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the generation's load at 207**: to the spin's head or the entry word's load. -/
theorem seen208_run {u : MachineState} (hu : WAt k sp p 208 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 55 st ∨ WAt k sp p 195 st) u :=
  wwalk (ret := 0) hp seen208 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inr (leaf_wat hnw hu hs rfl rfl hq)), trivial⟩

/-- **After the entry word's load**: to the load at 191 (the entry word closed), or to the join. -/
theorem try196_run {u : MachineState} (hu : WAt k sp p 196 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 191 st ∨ AtJoin k sp p st) u :=
  wwalk (ret := 0) hp try196 hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq)), trivial⟩

/-- **After the join**: on a failure to the load at 191 or to the join again; on a success into `drain`. -/
theorem after202_run {u : MachineState} (hu : WAt k sp p 202 u) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 191 st ∨ AtJoin k sp p st ∨ AtDrain k sp p st) u :=
  wwalk (ret := (Host.addrOf (k + 205)).toBitVec) hp after202 hnw hu ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (.inl (leaf_wat hnw hu hs rfl rfl hq)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq))),
      fun st ⟨hs, _, hq1, hq2⟩ ↦ .done _ (.inr (.inr ⟨hq1, hq2, by
        refine (hs.regs .rsp _ rfl).trans ?_
        show sp - 8#64 + BitVec.ofInt 64 0 = sp - 8#64
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], (hs.regs .rdi _ rfl).trans hu.r14,
        (hs.regs .r14 _ rfl).trans hu.r14,
        fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw _).toWFRo _ (hu.mapped n hn)⟩)), trivial⟩

/-- **After the join, by its outcome**: with ZF set (a success) into `drain`; with ZF clear to the load at 191 or to
the join again. -/
theorem after202_zf {u : MachineState} (hu : WAt k sp p 202 u) :
    Eventually (WAcc sp) (fun st ↦ (u.data.status.zf = false ∧ (WAt k sp p 191 st ∨ AtJoin k sp p st)) ∨
      (u.data.status.zf = true ∧ AtDrain k sp p st)) u :=
  wwalk (ret := (Host.addrOf (k + 205)).toBitVec) hp after202 hnw hu ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.2.1,
        .inl (leaf_wat hnw hu hs rfl rfl hq)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.2.1,
        .inr (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq)⟩),
      fun st ⟨hs, hc, hq1, hq2⟩ ↦ .done _ (.inr ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.1, hq1, hq2, by
        refine (hs.regs .rsp _ rfl).trans ?_
        show sp - 8#64 + BitVec.ofInt 64 0 = sp - 8#64
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], (hs.regs .rdi _ rfl).trans hu.r14,
        (hs.regs .r14 _ rfl).trans hu.r14,
        fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw _).toWFRo _ (hu.mapped n hn)⟩), trivial⟩

/-- **After the exit**: to the generation's load at 207. -/
theorem back206_run {u : MachineState} (hu : WAt k sp p 206 u) : Eventually (WAcc sp) (WAt k sp p 207) u :=
  wwalk (ret := 0) hp back206 hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ (leaf_wat hnw hu hs rfl rfl hq), trivial⟩

end

end

end ProverAsm.Threads.Pool
