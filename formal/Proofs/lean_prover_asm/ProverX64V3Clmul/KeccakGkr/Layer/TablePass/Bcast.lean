module

public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.LibcWitness.Steps
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# `vbroadcasti128` beside the symbolic executor (x86-64)

The symbolic executor does not follow `vbroadcasti128` from memory, which `RowMaps::rows` uses for its byte maps' tables. `stepB` is the executor's step with it, `execB` a
straight block by `stepB`, and `execB_go` its soundness: each step reads and writes only bytes of the environment's regions, as `exec_soundIn`.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- `VBROADCASTI128 dst, src`: both halves are the source's two lanes. -/
def bcast128 (dst : AvxDst .W256) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let ls ← S.readV src
  let S' ← S.writeV dst (mkLanes 4 fun j ↦ vlaneAt ls (j % 2))
  some (S', .fall)

/-- One directive's symbolic step, `vbroadcasti128` included. -/
def stepB : Directive → SState → Option (SState × Exit)
  | .instr (.avx .W64 _ (.vbroadcasti128 dst src)), S => bcast128 dst src S
  | d, S => stepD d S

/-- A block by `stepB`; only its last directive may branch. -/
def execB : List Directive → SState → Option (SState × Exit)
  | [], S => some (S, .fall)
  | d :: ds, S =>
    match stepB d S with
    | some (S', .fall) => execB ds S'
    | some (S', x) =>
      match ds with
      | [] => some (S', x)
      | _ :: _ => none
    | none => none

end

public section

section
variable [Kraken.Labels] {env : Env} {S S' : SState} {m : MachineData}

/-- The lanes of a 128-bit value in both halves. -/
theorem vecOk_bcast128 {ls : List Sym} {y : BitVec 128} (h : VecOk env ls y) (hl : LaneWidth.W128.bits ≤ AvxWidth.W256.bits) :
    VecOk env (mkLanes 4 fun j ↦ vlaneAt ls (j % 2)) (BitVec.ofLanes .W256 .W128 (fun _ ↦ y) hl) := by
  refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_
  have hj2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← h (j % 2) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (BitVec.getLsbD · (64 * (j % 2) + i)) (lane_ofLanes .W256 .W128 (fun _ ↦ y) hl (j / 2) (by simp only [LaneWidth.bits, AvxWidth.bits]; omega))
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', LaneWidth.bits] at e
  rw [getLsbD_lane64, getLsbD_lane64, ← e]
  simp only [hi, show 64 * (j % 2) + i < 128 by omega, decide_true, Bool.true_and, show 128 * (j / 2) + (64 * (j % 2) + i) = 64 * j + i by omega]

/-- **`vbroadcasti128` is Kraken's.** -/
theorem ok_bcast128 {dst : AvxDst .W256} {src : AvxRegOrMem .W128} {x : Exit} (hwf : env.WFRo) (hm : Match env S m) (h : bcast128 dst src S = some (S', x))
    (p : Std.Rco Int64) (hl : LaneWidth.W128.bits ≤ AvxWidth.W256.bits) :
    (src.interp m p (fun y s ↦ s.setAvx dst (BitVec.ofLanes .W256 .W128 (fun _ ↦ y) hl) p (fun m' ↦ .done ⟨m', p.upper⟩))).AllEnv env
      (fun st ↦ Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [bcast128, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hls p fun y hy ↦ hm.writeV hwf hS (vecOk_bcast128 hy hl) p fun _ hm' ↦ done_fall hm'

end

section
variable [Host] {env : Env}

theorem stepB_okE {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k) {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo)
    (hm : Match env S m) (h : stepB d S = some (S', x)) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1Env env Host.exe) (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st) ⟨m, Host.addrOf k⟩ := by
  unfold stepB at h
  split at h
  · apply Host.eventually_of_interpE hdp
    exact ok_bcast128 (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h (by decide)
  · exact stepD_okE hdp hwf hm h hret

theorem execB_okE {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k) {S S' : SState} {x : Exit} (hx : execB ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) {m : MachineData} (hm : Match env S m) :
    Eventually (step1Env env Host.exe) (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ := by
  induction ds generalizing k S m with
  | nil => cases hx; exact Eventually.done _ ⟨hm, rfl⟩
  | cons d ds ih =>
    have hd' := hk.cons
    unfold execB at hx
    have hlen : k + 1 + ds.length = k + (d :: ds).length := by simp [Nat.add_assoc, Nat.add_comm 1]
    split at hx
    · next S₁ hd =>
      refine eventually_trans _ _ _ _ (stepB_okE hk hwf hm hd nofun) fun st ⟨hm₁, hpc⟩ ↦ ?_
      obtain ⟨m₁, pc⟩ := st
      obtain rfl : pc = Host.addrOf (k + 1) := hpc
      rw [← hlen] at hret ⊢
      exact ih hd'.2 hx hret hm₁
    · next S₁ x₁ _ hd =>
      split at hx
      · cases hx
        exact stepB_okE hk hwf hm hd hret
      · cases hx
    · cases hx

/-- **A block of placed code by `execB`**, by the steps of any relation that has the code's own steps within `Rd` and `Wr`. -/
theorem execB_go {code : List Directive} {k i n : Nat} (hp : Placed code k) (hn : i + n ≤ code.length) (h0 : n ≠ 0) {S S' : SState} {x : Exit}
    (hx : execB ((code.drop i).take n) S = some (S', x)) (hwf : env.WFRo) (hret : ∀ l, x ≠ .call l) {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}
    (hl : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually tr (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf (k + (i + n))) st) st := by
  have hlen : ((code.drop i).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  have hk : ((code.drop i).take n).IsInfixAt Host.prog (k + i) := List.IsInfixAt.trans (show List.IsInfixAt _ code i from List.take_prefix _ _) hp.1 fun e ↦ by
    rw [e] at hlen; exact h0 hlen.symm
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have h := execB_okE hk hx hwf (fun l h ↦ absurd h (hret l)) hm
  rw [hlen, Nat.add_assoc] at h
  exact Eventually.of_imp hl (h.accMono (Env.rd_sub hRd) (Env.wr_sub hWr))

end

end

end NativeRustcX64.Sym
