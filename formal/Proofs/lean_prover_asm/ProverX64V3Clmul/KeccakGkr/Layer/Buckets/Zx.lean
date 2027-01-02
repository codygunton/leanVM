module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Sound.VecOps
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# Walks through `vpmovzxdq` (x86-64)

The symbolic executor has no rule for `vpmovzxdq`, which widens the payloads' packs. A walk stops there (`Stop.stuck`). `runZ` takes the step (`zxS`: the four dwords of
a register or of 16 bytes of memory, each in its lane) and goes on, as often as it must. `runZ_dfR`: its leaves are reached, as a walk's are.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift walk_dfR)
open Kraken.X64

@[expose] public section

/-- The lanes that `vpmovzxdq` reads. -/
def zxSrc (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option (List Sym)
  | .avx r => S.vreg r.base
  | .mem a => do
    let x ← S.addr a
    S.loadV x 2

/-- **`vpmovzxdq`** to a YMM register: dword `j` of the source in lane `j`. -/
def zxS : Directive → SState → Option SState
  | .instr (.avx .W64 .W256 (.vpmovzx .W32 .W64 dst src)), S => do
    let ls ← zxSrc S src
    some (S.setVReg dst.base (mkLanes 4 fun j ↦ dword ls j))
  | _, _ => none

/-- **A walk through at most `n` `vpmovzxdq`s.** -/
def runZ (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Nat → Nat → SState → Option (List Leaf)
  | 0, i, S => run code jt cuts i S
  | n + 1, i, S => do
    let lv ← run code jt cuts i S
    let ls ← lv.mapM fun lf ↦ match lf.stop with
      | .stuck j => match (code[j]?).bind fun d ↦ zxS d lf.S with
        | some S' => (runZ code jt cuts n (j + 1) S').map (·.map fun lf' ↦ { lf' with conds := lf'.conds ++ lf.conds })
        | none => some [lf]
      | _ => some [lf]
    some ls.flatten

end

public section
variable [Host] {env : Env}

/-- The dwords of a source, zero-extended: `vpmovzxdq`'s lanes. -/
theorem vecOk_zx {ls : List Sym} {x : BitVec 128} (h : VecOk env ls x) :
    VecOk env (mkLanes 4 fun j ↦ dword ls j) (BitVec.extendLanes (simdW := .W256) .W32 .W64 false x) := by
  refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_
  rw [lane64_eq_lane, BitVec.extendLanes, Lanes.toBitVec, lane_ofLanes .W256 .W64 _ _ j (lt_lanes (w := .W256) hj), lanes_get_ofFn]
  simp only [Width.toLaneWidth, Width.bits]
  rw [eval_dword_ext, ← h.dw32 (k := j) (by omega), dw32_eq_lane]
  rfl

theorem zxS_okE {d : Directive} {k : Nat} (hk : [d].IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : zxS d S = some S') :
    Eventually (step1Env env Host.exe) (fun st ↦ Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interpE hk
  unfold zxS at h
  split at h
  · rename_i dst src
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ls, hls, rfl⟩ := h
    cases src with
    | avx r =>
      have h128 : ∀ w : AvxWidth, 128 ≤ w.bits := fun w ↦ by cases w <;> decide
      have hv : VecOk env ls ((m.zmms.get r).setWidth 128) := by
        intro j hj
        rw [← hm.getV hls j (Nat.lt_of_lt_of_le hj (h128 _))]
        refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
        rw [getLsbD_lane64, getLsbD_lane64, BitVec.getLsbD_setWidth]
        simp only [hi, decide_true, Bool.true_and, show 64 * j + i < 128 by omega]
      exact ⟨hm.setAvxReg dst (vecOk_zx hv) (by rw [length_mkLanes]; exact Nat.le_refl _), rfl⟩
    | mem a =>
      simp only [zxSrc, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
      obtain ⟨xa, hxa, hl⟩ := hls
      obtain ⟨hlen, hld⟩ := hm.loadV hwf hl
      have hrd := hm.loadV_rd hwf hl
      simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpLowBytes]
      rw [hm.addr hxa ⟨Host.addrOf k, Host.addrOf (k + 1)⟩]
      refine Kraken.Effects.AllAcc.read hrd ?_
      change Kraken.Effects.AllAcc _ _ _ (match Mem.loadInt m.dmem (xa.eval env) (8 * 2) with | some i => _ | none => _)
      rw [hld]
      exact ⟨hm.setAvxReg dst (vecOk_zx (vecOk_ofInt (by decide) ls)) (by rw [length_mkLanes]; exact Nat.le_refl _), rfl⟩
  · cases h

variable {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem mem_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, _, ha => by cases ha
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, hb, e⟩ := mem_of_mapM hys a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

omit [Host] in
theorem allOf_append {α : Type} {P : α → Prop} {l' : List α} : ∀ {l : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, h' => h'
  | _ :: _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

/-- **`runZ`'s leaves are reached**, with the direction flag kept, under `tr`. -/
theorem runZ_dfR {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hl : Lift tr Rd Wr) (hwf : env.WFRo)
    (hin : EnvIn Rd Wr env) : ∀ (n : Nat) {i : Nat} {S : SState} {lv : List Leaf}, runZ code jt cuts n i S = some lv → (∀ lf ∈ lv, lf.stop.RetOk env k) →
      ∀ {st : MachineState}, st.pc = Host.addrOf (k + i) → Match env S st.data →
        Eventually tr (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st
  | 0, _, _, _, hw, hret, _, hpc, hm => walk_dfR hp hl hw hwf hin hret hpc hm
  | n + 1, i, S, lv, hw, hret, st, hpc, hm => by
    simp only [runZ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hw
    obtain ⟨lv0, h0, ls, hls, rfl⟩ := hw
    have hmem := mem_of_mapM hls
    refine eventually_trans _ _ _ _ (walk_dfR hp hl h0 hwf hin (fun lf hlf ↦ ?_) hpc hm) fun st1 ⟨lf, hlf, hH, hdf⟩ ↦ ?_
    · obtain ⟨b, hb, e⟩ := hmem lf hlf
      cases hs : lf.stop with
      | stuck j => trivial
      | _ =>
        rw [hs] at e
        cases e
        exact hs ▸ hret lf (List.mem_flatten.2 ⟨_, hb, List.mem_singleton_self _⟩)
    · obtain ⟨b, hb, e⟩ := hmem lf hlf
      have same : b = [lf] → Eventually tr (fun st' ↦ ∃ lf ∈ ls.flatten, lf.Holds env k st' ∧ st'.data.df = st.data.df) st1 := fun he ↦
        .done _ ⟨lf, List.mem_flatten.2 ⟨_, hb, he ▸ List.mem_singleton_self _⟩, hH, hdf⟩
      split at e
      · rename_i j hs
        split at e
        · rename_i S' hS
          obtain ⟨d, hd, hz⟩ := Option.bind_eq_some_iff.1 hS
          obtain ⟨lv', hr, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨hm1, hc1, hs1⟩ := hH
          rw [hs] at hs1
          obtain ⟨m1, pc1⟩ := st1
          obtain rfl : pc1 = Host.addrOf (k + j) := hs1
          have hsub : ∀ lf' ∈ lv', { lf' with conds := lf'.conds ++ lf.conds } ∈ ls.flatten := fun lf' h' ↦
            List.mem_flatten.2 ⟨_, hb, List.mem_map.2 ⟨lf', h', rfl⟩⟩
          refine Eventually.thenR hl (Eventually.accMono (fun _ ⟨r, b, n, hr, i, hi, e⟩ ↦ e ▸ (hin r b n hr i hi).1)
            (fun _ ⟨r, b, n, hr, hn, i, hi, e⟩ ↦ e ▸ (hin r b n hr i hi).2 hn) (zxS_okE (Cfg.placed_infix hp hd) hwf hm1 hz)) fun st2 ⟨hm2, hp2⟩ ↦ ?_
          refine (runZ_dfR hp hl hwf hin n hr (fun lf' h' ↦ by have := hret _ (hsub lf' h'); exact this) hp2 hm2).monoR fun st3 ⟨lf', h', ⟨hm3, hc3, hs3⟩, hd3⟩ ↦
            ⟨_, hsub lf' h', ⟨hm3, ?_, hs3⟩, hd3.trans ((hm2.df.trans hm1.df.symm).trans hdf)⟩
          exact allOf_append hc3 hc1
        · exact same (Option.some.inj e).symm
      · exact same (Option.some.inj e).symm

#guard_axioms runZ_dfR

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
