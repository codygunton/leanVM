module

public import ProverX64V3Clmul.Runtime.Ghost.Run
public import ProverX64V3Clmul.Runtime.Ghost.Call
public import Elf.X64.Sym.Cfg.Acc
import ProverAsm.Heavy

/-!
# A claim's ghost run is its confined walk in the machine (x86-64)

`ClaimStep` is a step relation on a claim's ghost states: an instruction, or a call of `memcpy`, `memmove`, `memset` or `bcmp`, that keeps to the
claim's bytes (`GRd`, `GWr`); or a call of the allocator under its contract at the ghost runtime (`GAlloc`). The executor's lemmas take any step relation
(`Elf.X64.Sym.Cfg.Acc`), and the ghost runtime's contracts hold under this one (`ghost_malloc`, ...). So a function's sequential
proof, stated for any step relation, is a proof about the ghost run.

**`ghost_alloc`**: a run under `ClaimStep` to `Q` gives the claim's walk `AllocGo` in the machine, from each state that the ghost state stands for (`Sim`),
to the states that a state of `Q` stands for.

**The limit.** The ghost memory follows the real one by segments: `RunStepIn.pair` covers the steps between two calls of the allocator; each call goes
through its contract on the real memory; and `GAlloc.lift` then rebuilds the ghost memory from the call's actual effects and the blocks that the claim
owns. No fact of the ghost memory about bytes off the claim's is one of the real memory.

**The number of segments.** `AllocGo` asks for one number before the walk. The ghost run ends from each return of each call, with a number that depends on the
return; `state_bdd` gives one for all returns of a call, and a walk with fewer calls pauses at its end (`AllocGo.more`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open NativeRustcX64.Sym.Cfg (SpecR)

@[expose] public section

/-- **One step of a claim's ghost run** (see the module's docstring). -/
def ClaimStep [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (g : MachineState)
    (mid : MachineState → Prop) : Prop :=
  RunStepIn Host.exe (ghostRt rt S tb R W m) (GRd S R W m g.data.dmem) (GWr S W m g.data.dmem) g mid ∨ GAlloc rt S tb R W m g mid

/-- The machine's states that a state of `Q` stands for. -/
def Stands [Kraken.Labels] (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (Q : MachineState → Prop)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ g, Sim S tb R W m g st bs ∧ Q g

end

public section

section
variable [Kraken.Labels] {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- Steps of other claims keep `Sim`. -/
theorem Sim.others {g st : MachineState} {bs : List (BitVec 64 × Nat)} {d' : DataMem} (h : Sim S tb R W m g st bs)
    (hd : ∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) : Sim S tb R W m g ⟨{ st.data with dmem := d' }, st.pc⟩ bs :=
  ⟨by have := h.data
      show ({ st.data with dmem := d' } : MachineData) = { g.data with dmem := d' }
      rw [this], h.pc, fun q hq ↦ (hd q hq).trans (h.rd q hq), h.base, h.own⟩

theorem allocWr_rd {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocWr S W m bs q) : AllocRd S R W m bs q :=
  .inr (h.imp_right (Or.imp_right .inr))

/-- The memories of a claim's ghost run and of the machine, at the start of a step. -/
theorem Sim.pair {gd : MachineData} {gpc : Int64} {d : DataMem} {bs : List (BitVec 64 × Nat)}
    (h : Sim S tb R W m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ bs) :
    MemPair (GRd S R W m gd.dmem) (GWr S W m gd.dmem) (AllocRd S R W m bs) (AllocWr S W m bs) gd.dmem d gd.dmem d := by
  obtain ⟨σ, hi, hla, hp⟩ := h.own
  refine .init (fun q hq _ ↦ allocRd_iff.mpr (hq.imp_right fun h ↦ (hi.marked.mp h).perm hp))
    (fun q hq _ ↦ hq.2.imp_right (Or.imp_right fun h ↦ (hi.marked.mp h).perm hp)) h.rd fun q hq hm ↦ ?_
  rw [h.rd q (allocWr_rd hq)]
  exact hm

/-- After a step. -/
theorem Sim.step {gd : MachineData} {gpc : Int64} {d d₁ : DataMem} {bs : List (BitVec 64 × Nat)} {st' : MachineState}
    (h : Sim S tb R W m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ bs)
    (hf : MemPair (GRd S R W m gd.dmem) (GWr S W m gd.dmem) (AllocRd S R W m bs) (AllocWr S W m bs) gd.dmem d d₁ st'.data.dmem) :
    Sim S tb R W m ⟨{ st'.data with dmem := d₁ }, st'.pc⟩ st' bs ∧ Ran S W m bs d st'.data.dmem := by
  obtain ⟨σ, hi, hla, hp⟩ := h.own
  refine ⟨⟨rfl, rfl, hf.rd, fun q hq ↦ hf.dom q ▸ h.base q hq, σ, ?_, ?_, hp⟩, fun q hq ↦ (hf.out q hq).2, hf.kept⟩
  · have hd : ∀ q, σ.own q → d₁.get? q = gd.dmem.get? q := fun q ho ↦ (hf.out q fun hw ↦ by
      obtain ⟨h1, h2⟩ := (hi.own q).mp ho
      rcases hw with hw | hw | hw
      · exact h1 (.inl (.inr (.inl hw)))
      · exact h1 (.inl (.inr (.inr (.inl hw))))
      · exact h2 (hw.perm hp.symm)).1
    exact ⟨hi.own, hi.hole, hi.base, fun q hq ↦ (hd q (hi.hole q hq)).trans (hi.marks q hq),
      fun q hq ↦ hd q hq ▸ hi.full q hq, hi.tls, hi.thr⟩
  · exact ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ (hf.dom _).symm ▸ (hla.2.2 b hb).1 i hi, (hla.2.2 b hb).2⟩⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {stop : MachineState → Prop}
  {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **More segment ends than the walk has calls**: the claim pauses at its end. -/
theorem AllocGo.more (hE : ∀ bs st d', End bs st → (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
      End bs ⟨{ st.data with dmem := d' }, st.pc⟩) (j : Nat) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End (k + j) bs st
  | 0, bs, st, h => by
    have wait : ∀ (j : Nat) (st : MachineState), End bs st → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End j bs st := by
      intro j
      induction j with
      | zero => intro st h; rw [AllocGo]; exact .done _ (.inr ⟨.refl _, h⟩)
      | succ j ih =>
        intro st h
        rw [AllocGo]
        exact .done _ (.inr ⟨.refl _, .pause fun d' hd ↦ ⟨trivial, ih _ (hE bs st d' h hd)⟩⟩)
    rw [AllocGo] at h
    rw [Nat.zero_add]
    exact .run (Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (wait j st1)))
  | k + 1, bs, st, h => by
    rw [AllocGo] at h
    rw [show k + 1 + j = (k + j) + 1 by omega, AllocGo]
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦
      ⟨trivial, AllocGo.more hE j k bs' st' h3.2⟩)

/-- A walk whose end may be a stop. -/
theorem AllocGo.stops (hE : ∀ bs st, End bs st → stop st ∨ End' bs st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End k bs st → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End' k bs st
  | 0, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.elim .inl fun h1 ↦ (hE bs st1 h1.2).imp_right fun h2 ↦ ⟨h1.1, h2⟩
  | k + 1, bs, st, h => by
    rw [AllocGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ h2.mono fun bs' st' h3 ↦
      ⟨trivial, AllocGo.stops hE k bs' st' h3.2⟩)

/-- **A claim's ghost run is its confined walk in the machine** (see the module's docstring). -/
theorem ghost_alloc {Q : MachineState → Prop} {g : MachineState}
    (h : Eventually (ClaimStep rt S tb R W m) Q g) : ∀ (bs : List (BitVec 64 × Nat)) (st : MachineState), Sim S tb R W m g st bs →
      ∃ k, AllocGo rt S tb R W m (fun _ _ ↦ True) stop (Stands S tb R W m Q) k bs st := by
  have hE : ∀ bs st d', Stands S tb R W m Q bs st → (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
      Stands S tb R W m Q bs ⟨{ st.data with dmem := d' }, st.pc⟩ := fun bs st d' ⟨g, hs, hq⟩ hd ↦ ⟨g, hs.others hd, hq⟩
  induction h with
  | done g hq =>
    refine fun bs st hs ↦ ⟨0, ?_⟩
    rw [AllocGo]
    exact .done _ (.inr ⟨.refl _, g, hs, hq⟩)
  | step g mid hstep _ ih =>
    intro bs st hs
    obtain ⟨gd, gpc⟩ := g
    obtain ⟨sd, spc⟩ := st
    have hd := hs.data
    have hp := hs.pc
    dsimp only at hd hp
    subst hp
    generalize sd.dmem = d at hd
    subst hd
    rcases hstep with hstep | hstep
    · have hr := RunStepIn.pair hs.pair hstep
      obtain ⟨K, hK⟩ := state_bdd (fun st' k ↦ Stands S tb R W m mid bs st' →
        AllocGo rt S tb R W m (fun _ _ ↦ True) stop (Stands S tb R W m Q) k bs st')
        (fun st' k j h h' ↦ .more hE j k bs st' (h h')) fun st' ↦ by
          by_cases h' : Stands S tb R W m mid bs st'
          · obtain ⟨g', hs', hm⟩ := h'
            obtain ⟨k, hk⟩ := ih g' hm bs st' hs'
            exact ⟨k, fun _ ↦ hk⟩
          · exact ⟨0, fun h ↦ absurd h h'⟩
      refine ⟨K, .run (.step _ _ hr fun st' ⟨d₁, hf, hm⟩ ↦ ?_)⟩
      obtain ⟨hs', hran⟩ := hs.step hf
      exact .done _ (.inr ⟨hran, hK st' ⟨_, hs', hm⟩⟩)
    · obtain ⟨f, hcall⟩ := hstep.lift hs
      obtain ⟨K, hK⟩ := (state_bdd.prod Bdd.bool) (fun x k ↦ Stands S tb R W m mid (f x.1 x.2) x.1 →
        AllocGo rt S tb R W m (fun _ _ ↦ True) stop (Stands S tb R W m Q) k (f x.1 x.2) x.1)
        (fun x k j h h' ↦ .more hE j k _ x.1 (h h')) fun x ↦ by
          by_cases h' : Stands S tb R W m mid (f x.1 x.2) x.1
          · obtain ⟨g', hs', hm⟩ := h'
            obtain ⟨k, hk⟩ := ih g' hm _ x.1 hs'
            exact ⟨k, fun _ ↦ hk⟩
          · exact ⟨0, fun h ↦ absurd h h'⟩
      refine ⟨K + 1, ?_⟩
      rw [AllocGo]
      refine .done _ (.inr ⟨.refl _, hcall.mono fun bs' st' h' ↦ ⟨trivial, ?_⟩⟩)
      obtain ⟨⟨i, rfl⟩, h'⟩ := h'
      exact hK (st', i) h'

/-! ## The executor's steps and the contracts under `ClaimStep` -/

/-- A step within the claim's bytes is one of the ghost run: the executor's `hlift`. -/
theorem ghost_lift {s : MachineState} {P : MachineState → Prop} (h : Sym.step1Acc (GRd S R W m s.data.dmem) (GWr S W m s.data.dmem) Host.exe s P) :
    ClaimStep rt S tb R W m s P :=
  .inl (.inl (Sym.step1Acc_iff.mp h))

/-- **`malloc`'s contract in the ghost run**, with stack of the claim's. -/
theorem ghost_malloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) : SpecR (ClaimStep rt S tb R W m) (Kraken.label! "malloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W m) S' σ m₁ ∧ 0 < (reg m₁ .rdi).toNat ∧ m₁.df = false) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ (∃ σ', Allocated (ghostRt rt S tb R W m) S' σ σ' m₁ m' (reg m' .rax) (reg m₁ .rdi).toNat
      (MallocAligned (reg m₁ .rdi).toNat)) ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.malloc hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`calloc`'s.** -/
theorem ghost_calloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) : SpecR (ClaimStep rt S tb R W m) (Kraken.label! "calloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W m) S' σ m₁ ∧ 0 < (reg m₁ .rdi).toNat * (reg m₁ .rsi).toNat ∧ m₁.df = false) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ CallocPost (ghostRt rt S tb R W m) S' σ m₁ m' ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.calloc hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`realloc`'s**, of a live block. -/
theorem ghost_realloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) (n0 : Nat) : SpecR (ClaimStep rt S tb R W m) (Kraken.label! "realloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W m) S' σ m₁ ∧ (reg m₁ .rdi, n0) ∈ σ.live ∧ 0 < (reg m₁ .rsi).toNat ∧ m₁.df = false) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ let p := reg m₁ .rdi; let n := (reg m₁ .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost (ghostRt rt S tb R W m) S' σ σ' (fun _ ↦ False) m₁ m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel (ghostRt rt S tb R W m) S' σ σ' (InRange p n0) (InRange p n0) m₁ m' ∧
          Handed S' σ σ' (InRange p n0) m₁ m' q n ∧ MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m₁.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m₁ m') ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.realloc hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`free`'s**, of a live block. -/
theorem ghost_free {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) (n : Nat) : SpecR (ClaimStep rt S tb R W m) (Kraken.label! "free")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W m) S' σ m₁ ∧ (reg m₁ .rdi, n) ∈ σ.live ∧ m₁.df = false) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ FreePost (ghostRt rt S tb R W m) S' σ n m₁ m' ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.free hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **The ghost run's first state**, from a claim's entry `st`: the claim holds no block. Its bytes are data memory off the hole. -/
theorem ghost_start {st : MachineState} (hb : ∀ q, GBase S R W m q → (st.data.dmem.get? q).isSome) (hh : ∀ q, GBase S R W m q → ¬ InHole q)
    (hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) :
    ∃ (g : DataMem) (σ : RtState), Sim S tb R W m ⟨{ st.data with dmem := g }, st.pc⟩ st [] ∧ RtAt (ghostRt rt S tb R W m) σ g ∧ σ.live = [] ∧
      ∀ q, GBase S R W m q → g.get? q = st.data.dmem.get? q := by
  classical
  obtain ⟨g, hg⟩ := exists_mem fun q ↦ if InHole q then some (markByte [] q) else if GBase S R W m q then st.data.dmem.get? q else some 0
  have hgb : ∀ q, GBase S R W m q → g.get? q = st.data.dmem.get? q := fun q hq ↦ by rw [hg, ite_eq_right (hh q hq), ite_eq_left hq]
  have hi : GInv S tb R W m ⟨fun q ↦ ¬ GBase S R W m q, [], fun i ↦ if i = 0 then tb else 0, fun _ ↦ 0, fun _ ↦ 0⟩ g :=
    ⟨fun q ↦ ⟨fun h ↦ ⟨h, inWords_nil⟩, fun h ↦ h.1⟩, fun q hq h ↦ hh q h hq, fun _ _ ↦ inWords_nil, fun q hq ↦ by rw [hg, ite_eq_left hq],
      fun q ho ↦ by
        rw [hg]
        repeat' split
        all_goals rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hla : LiveApart ⟨fun q ↦ ¬ GBase S R W m q, [], fun i ↦ if i = 0 then tb else 0, fun _ ↦ 0, fun _ ↦ 0⟩ g :=
    ⟨fun _ h ↦ (nomatch h), List.Pairwise.nil, fun _ h ↦ (nomatch h)⟩
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, GBase S R W m (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ .inr ⟨l, hl, inRange_at _ hi⟩
  refine ⟨g, _, ⟨rfl, rfl, fun q hq ↦ (hgb q (.inl hq)).symm, fun q hq ↦ ?_, _, hi, hla, .refl _⟩,
    ⟨hi, hla, fun l hl ↦ ⟨⟨fun i hi ↦ ?_, ?_⟩, (hgot l hl).2, fun i hi ho ↦ ho (got l hl i hi)⟩, fun _ h ↦ (nomatch h), hgp⟩, rfl, hgb⟩
  · show (g.get? q).isSome
    rw [hgb q hq]
    exact hb q hq
  · rw [hgb _ (got l hl i hi)]
    exact (hgot l hl).1.1 i hi
  · rw [← (hgot l hl).1.2]
    unfold wordOf
    exact congrArg List.sum (List.map_congr_left fun i hi ↦ by rw [hgb _ (got l hl i (List.mem_range.mp hi))])

end

end

#guard_axioms ghost_alloc
#guard_axioms ghost_start

end ProverAsm.Runtime
