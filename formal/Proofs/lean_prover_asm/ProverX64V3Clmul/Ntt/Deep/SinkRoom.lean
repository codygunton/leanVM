module

public import ProverX64V3Clmul.Ntt.Deep.IpRoom
public import ProverAsm.Commit.X64.Keep.SinkCallees
import ProverAsm.Heavy

/-!
# The Merkle sink with room in the heap

The first call of the sink allocates the tree's flags. `sinkRoom_callees`: with room for them the sink makes no stop.
The invariants with room are `Rooms`: an allocation takes its block's room and fails only without it. The room at the
entry and the room at the return are two runtimes, and the sink's contract names one (`sink_call`). So the run is at
`stepRt`: its invariant is the first at the entry's state and the second at each other state.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room
open ProverAsm.Commit.X64 ProverAsm.Commit.X64.Keep

@[expose] public section

/-- The runtime `rt` with the invariant of `Rb` at the state `σ`, and that of `Ra` at each other state. -/
def stepRt (rt Rb Ra : Runtime) (hb : Weaker Rb rt) (ha : Weaker Ra rt) (σ : RtState) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ1 d := (σ1 = σ ∧ Rb.Inv σ1 d) ∨ (σ1 ≠ σ ∧ Ra.Inv σ1 d)
  inv_frame σ1 d d' h hd := h.imp (.imp_right fun h ↦ Rb.inv_frame σ1 d d' h hd)
    (.imp_right fun h ↦ Ra.inv_frame σ1 d d' h hd)
  inv_rec σ1 d h := rt.inv_rec σ1 d (h.elim (fun h ↦ hb _ _ h.2) fun h ↦ ha _ _ h.2)
  inv_tls σ1 σ2 d h1 h2 := rt.inv_tls σ1 σ2 d (h1.elim (fun h ↦ hb _ _ h.2) fun h ↦ ha _ _ h.2)
    (h2.elim (fun h ↦ hb _ _ h.2) fun h ↦ ha _ _ h.2)

end

public section

section
variable [Host] {rt : Runtime} {S Ss S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {R : Nat → Runtime}

/-- **The sink with room for the tree's flags makes no stop**, its callees placed, from the contracts of `memset` and
`memcpy` and the invariants with room. -/
theorem sinkRoom_callees (hk : Absorb.AbsorbCode) (hR : Rooms R False S0) (hw : ∀ r, Weaker (R r) rt)
    (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hSs : Absorb.absorbStack S0 ≤ Ss)
    (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    SinkRoom rt R Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (blockRoom (2 ^ codeLogOf m0)) := by
  intro r σ k first xs m hpre hinv
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨σp, dp, hps, hg⟩ := h.flags
  obtain ⟨_, hpc⟩ := hk.sink
  obtain ⟨_, hpa⟩ := hk.absorb
  obtain ⟨_, hpi⟩ := hk.onceInit
  obtain ⟨_, hpf⟩ := hk.onceClosure
  have h4 : S0 ≤ leafHashStack S0 := by unfold leafHashStack; omega
  let E := stepRt rt (R (blockRoom (2 ^ codeLogOf m0) + r)) (R r) (hw _) (hw _) σ
  have hE : ∀ σ1 d, E.Inv σ1 d → (R r).Inv σ1 d := fun σ1 d h ↦
    h.elim (fun h ↦ hR.weak (Nat.le_add_left _ _) _ _ h.2) And.right
  -- the initializer's closure: the room is enough, and the state after it is another one
  have hcl : ∀ n ≤ 2 ^ codeLogOf m0, n < 2 ^ 63 → 0 < n → Once.ClosureAt E S0 σ n False := fun n hn h63 hn0 ↦
    Once.closure_at hpf h63 fun mc ⟨hrt, hp, hdf⟩ ↦ by
      subst hp
      obtain ⟨hst, hi, hrest⟩ := hrt
      have hi : (R (blockRoom (2 ^ codeLogOf m0) + r)).Inv σ mc.dmem := hi.elim And.right fun h ↦ absurd rfl h.1
      refine (hR.calloc _ r hn0 σ mc ⟨⟨hst, hR.weak (by unfold blockRoom; omega) _ _ hi, hrest⟩, rfl,
        hdf⟩).mono fun st ⟨e1, e2, ⟨⟨σ', ⟨⟨p1, p2, p3⟩, hal, hh⟩, hz⟩, hf⟩, e3⟩ ↦ ?_
      have hne : σ' ≠ σ := fun e ↦ by
        rcases hal with ⟨h0, -⟩ | ⟨-, -, -, hl⟩
        · exact hf h0
        · rw [e] at hl
          exact absurd (congrArg List.length hl) (by simp)
      exact ⟨e1, e2, ⟨σ', ⟨⟨p1, .inr ⟨hne, p2⟩, p3⟩, hal, hh⟩, hz⟩, e3, hf⟩
  refine (sink_call (Full := False) (rt' := E) (fun σ1 d h ↦ hw r _ _ (hE σ1 d h)) hpc hpa hpi (hk.onceCall_spec _)
    (hk.complete_runs hmc (Nat.le_refl _)) (hk.leafHash_spec hms hmc) (hk.hashMany_spec hmc) hmc h.pre h.stack h.image
    hps h.ctx (flags_of_pin hps hg) h1 h3 (by omega) (by omega) h2 hcl hpre (.inl ⟨rfl, hinv⟩)).mono fun st hs ↦ ?_
  obtain ⟨hpc, hrsp, ⟨σ', hrel, hrt, hkeep, hlive, hown, hnew, hold, hmono, hnh, hfr, hth⟩, hsv, hdf, hh⟩ :=
    hs.resolve_right And.right
  exact ⟨hpc, hrsp, σ', ⟨⟨hrel, ⟨⟨hw r _ _ (hE _ _ hrt.1), hrt.2⟩, hkeep, hown, hlive,
    fun b hb hn p hp ↦ (hnew b hb hn p hp).elim .inl fun h ↦ h.elim .inr fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _),
    hnh, fun b hb ↦ (hold b hb).imp_right fun h ↦ h.resolve_right fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _),
    hmono, hth⟩, hfr⟩, hsv, hdf, hh⟩, hE _ _ hrt.1⟩

end

end

#guard_axioms sinkRoom_callees

end ProverX64V3Clmul.Ntt.Deep
