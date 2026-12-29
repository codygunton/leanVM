module

public import ProverX64V3Clmul.Execute.Links.Env
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the walks' environment

`renv F a st rs ro`: the environment of a machine state `st` of the closure: region 0 the frame (the
104 bytes at `F`: a callee's return address, 40 bytes of locals, the six pushes, the return
address), region 1 the segment (272 bytes at `a`), then the regions `rs`, those of `ro` read-only.
RSP is `F + 8` in the body, R12 the segment.

- `Base F a d`: the frame and the segment data memory in `d`, not wrapping, apart;
- `renv_wf`: the environment is well formed when `Base` holds and each further region is `Off`;
- `match_body`: `bodyS`'s state describes a body state.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (RunCfg)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn RAcc)
open ProverX64V3Clmul.Execute.Links (apart_symm ofInt0 allOf_append allOf_mono' Exp chk allOf_of_chkL)

@[expose] public section

/-- The frame's bytes. -/
def fr : Nat := 104

/-- The environment of `st` in the closure: the frame at `F`, the segment at `a`, then `rs`, `ro`
read-only. -/
abbrev renv (F a : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat))
    (ro : List Nat) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, fr) :: (a, 272) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- The frame and the segment: data memory, not wrapping, apart, the run `E`'s. -/
structure Base (E : RunCfg) (F a : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F fr
  frameNw : NoWrap F fr
  self : Mapped d a 272
  selfNw : NoWrap a 272
  apart : Apart F fr a 272
  own : ∀ d q, InRange F fr q ∨ InRange a 272 q → E.Rd d q ∧ E.Wr d q

/-- A further region: mapped, not wrapping, apart from the frame and the segment, the run `E`'s to read. -/
def Off (E : RunCfg) (F a : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F fr b n ∧ Apart a 272 b n ∧ ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i)

/-- **A state of the body**: the frame (RSP at its offset 8), the segment (R12), the regions `ex`
from region 2 (`ro` read-only), the registers `k` and aliases `al` given. -/
def bodyS (ro ex : List Nat) (k : List (Reg64 × Sym) := []) (al : List (Sym × Nat × Int) := []) :
    SState :=
  initRo ro ([fr, 272] ++ ex) (k ++ [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) [] [] al

/-- The entry's state: RSP at the return address, RSI the segment. -/
def entS : SState := initRo [] [fr, 272] [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0)] [] [] []

end

public section

/-- **A part of a region apart from both** is a further region where the run may read it. -/
theorem Off.of_part {E : RunCfg} {F a b : BitVec 64} {n o k : Nat} {d : DataMem}
    (h : Mapped d b n ∧ NoWrap b n ∧ Apart F fr b n ∧ Apart a 272 b n) (hk : o + k ≤ n) (hk0 : 0 < k)
    (hrd : ∀ i < k, E.Rd d (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) : Off E F a d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, hF, hM⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, hrd⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (o + i) (by omega)
  · unfold NoWrap; omega
  · unfold Apart at *; omega
  · unfold Apart at *; omega

/-- **The environment is well formed**, with no further region or one. -/
theorem renv_wf {E : RunCfg} {F a : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hb : Base E F a st.dmem) (hl : rs.length ≤ 1)
    (hrs : ∀ e ∈ rs, Off E F a st.dmem e.1 e.2) : (renv F a st rs ro ret).WFRo := by
  have hget : ∀ r b n, (renv F a st rs ro ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = fr) ∨ (r = 1 ∧ b = a ∧ n = 272) ∨
        (r = 2 ∧ Off E F a st.dmem b n) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · simp only [List.getElem?_cons_succ] at h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
      have h0 : i = 0 := by omega
      exact .inr (.inr ⟨by rw [h0], hrs _ (e ▸ List.getElem_mem hi)⟩)
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' _ hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, h⟩
    · exact hb.frameNw
    · exact hb.selfNw
    · exact h.2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, h⟩
    · exact hb.frame
    · exact hb.self
    · exact h.1
  · rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, o⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, o'⟩
    · exact absurd rfl hne
    · exact hb.apart
    · exact o'.2.2.1
    · exact apart_symm hb.apart
    · exact absurd rfl hne
    · exact o'.2.2.2.1
    · exact apart_symm o.2.2.1
    · exact apart_symm o.2.2.2.1
    · exact absurd rfl hne

/-- **The environment's regions are the run's**, the further ones `rs` as `RAcc` says. -/
theorem renv_in {E : RunCfg} {F a : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hb : Base E F a st.dmem) (hrs : RAcc E st.dmem ro rs) :
    OIn E (renv F a st rs ro ret) := by
  have hin : ∀ {b : BitVec 64} {n i : Nat}, i < n → InRange b n (b + BitVec.ofNat 64 i) := fun {b n i} hi ↦ by
    show (b + BitVec.ofNat 64 i - b).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  intro r b n h i hi
  match r, h with
  | 0, h => cases h; exact (hb.own _ _ (.inl (hin hi))).imp_right fun h _ ↦ h
  | 1, h => cases h; exact (hb.own _ _ (.inr (hin hi))).imp_right fun h _ ↦ h
  | r + 2, h => exact hrs r b n h i hi

/-- **A walk whose leaves are the expected ones** under the run `E`, the continuation given for each. -/
theorem walk_exp [Host] {E : RunCfg} (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)}
    {cuts : List Nat} {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {es : List Exp}
    (hw : chk (run code jt cuts i S) es = true) (hwf : env.WFRo) (hin : OIn E env)
    (hret : AllOf (fun e ↦ e.stop.RetOk env k) es) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match env S st'.data →
      CondsOk env e.conds → e.stop.Ok env k st' → Eventually E.tr R st') es)
    (hd : env.mem0 = st.data.dmem := by rfl) : Eventually E.tr R st := by
  unfold chk at hw
  split at hw
  · rename_i lv hlv
    refine ProverX64V3Clmul.Execute.SegWalk.Callee.walk_in hE hp hlv hwf hin (allOf_of_chkL hw ?_) hpc hm (allOf_of_chkL hw ?_) hd
    · exact allOf_mono' (fun e h _ _ ↦ h) hret
    · exact allOf_mono' (fun e h S hS st' ⟨h1, h2, h3⟩ ↦ h S hS st' h1 h2 h3) cont
  · cases hw

variable [Kraken.Labels] {F a : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
  {ro : List Nat} {ret : BitVec 64}

omit [Kraken.Labels] in
/-- The base of region 2. -/
theorem renv_base2 {b : BitVec 64} {n : Nat} : (renv F a st [(b, n)] ro ret).base 2 = b := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem renv_base1 : (renv F a st rs ro ret).base 1 = a := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem renv_base0 : (renv F a st rs ro ret).base 0 = F := by simp [Env.base, Env.ofMachine]

/-- **`bodyS`'s state describes a body state**: RSP at the frame's offset `8`, R12 the segment; the
further regions `rs` of sizes `ex`, the registers `k` and aliases as given. -/
theorem match_body {ex : List Nat} {k : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    (hreg : RegionsOk ex rs) (hrsp : rspOf st = F + 8#64) (hr12 : reg st .r12 = a)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (renv F a st rs ro ret)) k)
    (hal : AllOf (fun p => p.1.eval (renv F a st rs ro ret) =
      (renv F a st rs ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (renv F a st rs ro ret) (bodyS ro ex k al) st := by
  have hk' : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (renv F a st rs ro ret))
      (k ++ [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) := by
    refine allOf_append hk ⟨?_, ?_, trivial⟩
    · show rspOf st = F + BitVec.ofInt 64 8
      rw [hrsp]; rfl
    · show reg st .r12 = a + BitVec.ofInt 64 0
      rw [ofInt0]; exact hr12
  exact match_ofMachine_ro (m := st) (regions := (F, fr) :: (a, 272) :: rs)
    (vars := fun _ ↦ 0) (ret := ret) (ro := ro) (sregions := [fr, 272] ++ ex)
    (known := k ++ [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := al) (by simp only [List.cons_append, List.nil_append, RegionsOk, true_and]; exact hreg)
    hk' trivial trivial hal

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
