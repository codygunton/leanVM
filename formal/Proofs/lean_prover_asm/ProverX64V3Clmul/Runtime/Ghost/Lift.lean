module

public import ProverX64V3Clmul.Runtime.Ghost.Run
public import ProverX64V3Clmul.Runtime.Ghost.Call
public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Runtime.X64.CallRule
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

/-- **One step of a claim's ghost run** (see the module's docstring). It writes and frees no byte of the shared blocks `H`. -/
def ClaimStep [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (m : MachineData) (g : MachineState)
    (mid : MachineState → Prop) : Prop :=
  RunStepIn Host.exe (ghostRt rt S tb R W X m).loose (GRd S R W m g.data.dmem) (GWr S W H m g.data.dmem) g mid ∨ GAlloc rt S tb R W X H m g mid

/-- The machine's states that a state of `Q` stands for: the claim holds the blocks `bs` and reads the blocks `H`. -/
def Stands [Host] (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (m : MachineData) (Q : MachineState → Prop)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ g, Sim S tb R W X m g st (bs ++ H) ∧ Q g

end

public section

section
variable [Host] {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {m : MachineData}

/-- Steps of other claims keep `Sim`. -/
theorem Sim.others {g st : MachineState} {bs : List (BitVec 64 × Nat)} {d' : DataMem} (h : Sim S tb R W X m g st bs)
    (hd : ∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) : Sim S tb R W X m g ⟨{ st.data with dmem := d' }, st.pc⟩ bs :=
  ⟨by have := h.data
      show ({ st.data with dmem := d' } : MachineData) = { g.data with dmem := d' }
      rw [this], h.pc, fun q hq ↦ (hd q hq).trans (h.rd q hq), h.base, h.own⟩

theorem allocWr_rd {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocWr S W m bs q) : AllocRd S R W m bs q :=
  .inr (h.imp_right (Or.imp_right .inr))

/-- The memories of a claim's ghost run and of the machine, at the start of a step. -/
theorem Sim.pair {gd : MachineData} {gpc : Int64} {d : DataMem} {bs H : List (BitVec 64 × Nat)}
    (h : Sim S tb R W X m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ (bs ++ H)) :
    MemPair (GRd S R W m gd.dmem) (GWr S W H m gd.dmem) (AllocRd S (fun q ↦ R q ∨ InWords H q) W m bs) (AllocWr S W m bs) gd.dmem d gd.dmem d := by
  obtain ⟨σ, hi, hla, hp⟩ := h.own
  refine .init (fun q hq _ ↦ allocRd_shared.mpr (allocRd_iff.mpr (hq.imp_right fun h ↦ (hi.marked.mp h).perm hp)))
    (fun q hq _ ↦ hq.2.imp_right (Or.imp_right fun h ↦ (inWords_append.mp ((hi.marked.mp h.1).perm hp)).resolve_right h.2))
    (fun q hq ↦ h.rd q (allocRd_shared.mp hq)) fun q hq hm ↦ ?_
  rw [h.rd q (allocRd_shared.mp (allocWr_rd hq))]
  exact hm

/-- After a step. -/
theorem Sim.step {gd : MachineData} {gpc : Int64} {d d₁ : DataMem} {bs H : List (BitVec 64 × Nat)} {st' : MachineState}
    (h : Sim S tb R W X m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ (bs ++ H))
    (hf : MemPair (GRd S R W m gd.dmem) (GWr S W H m gd.dmem) (AllocRd S (fun q ↦ R q ∨ InWords H q) W m bs) (AllocWr S W m bs) gd.dmem d d₁ st'.data.dmem) :
    Sim S tb R W X m ⟨{ st'.data with dmem := d₁ }, st'.pc⟩ st' (bs ++ H) ∧ Ran S W m bs d st'.data.dmem ∧
      ∀ q, GBase S R W X m q ∧ ¬ W q ∧ ¬ scratchRet m S q ∨ InWords H q → d₁.get? q = gd.dmem.get? q := by
  obtain ⟨σ, hi, hla, hp⟩ := h.own
  have live : ∀ q, InWords bs q → InWords σ.live q := fun q hq ↦ (inWords_append.mpr (.inl hq)).perm hp.symm
  refine ⟨⟨rfl, rfl, fun q hq ↦ hf.rd q (allocRd_shared.mpr hq), fun q hq ↦ hf.dom q ▸ h.base q hq, σ, ?_, ?_, hp⟩, ⟨fun q hq ↦ (hf.out q hq).2, hf.kept⟩,
    fun q hq ↦ (hf.out q fun hw ↦ ?_).1⟩
  · have hd : ∀ q, σ.own q → d₁.get? q = gd.dmem.get? q := fun q ho ↦ (hf.out q fun hw ↦ by
      obtain ⟨h1, h2⟩ := (hi.own q).mp ho
      rcases hw with hw | hw | hw
      · exact h1 (.inl (.inr (.inl hw)))
      · exact h1 (.inl (.inr (.inr (.inl hw))))
      · exact h2 (live q hw)).1
    exact ⟨hi.own, hi.hole, hi.base, fun q hq ↦ (hd q (hi.hole q hq)).trans (hi.marks q hq),
      fun q hq ↦ hd q hq ▸ hi.full q hq, hi.tls, hi.thr⟩
  · exact ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ (hf.dom _).symm ▸ (hla.2.2 b hb).1 i hi, (hla.2.2 b hb).2⟩⟩
  · rcases hq with ⟨h1, h2, h3⟩ | hq
    · exact hw.elim h2 fun hw ↦ hw.elim h3 fun hw ↦ hi.base q h1 (live q hw)
    · have hl : InWords σ.live q := (inWords_append.mpr (.inr hq)).perm hp.symm
      rcases hw with hw | hw | ⟨b, hb, hin⟩
      · exact hi.base q (.inl (.inr (.inl hw))) hl
      · exact hi.base q (.inl (.inr (.inr (.inl hw)))) hl
      · obtain ⟨b', hb', hin'⟩ := hq
        have hb₁ := hla.2.2 b (hp.mem_iff.mpr (List.mem_append_left _ hb))
        have hb₂ := hla.2.2 b' (hp.mem_iff.mpr (List.mem_append_right _ hb'))
        have hap : Apart b.1 b.2 b'.1 b'.2 := (List.pairwise_append.mp ((hp.pairwise_iff (R := fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2)
          fun h ↦ by unfold Apart at h ⊢; omega).mp hla.2.1)).2.2 b hb b' hb'
        rw [inRange_nat (Nat.le_of_lt hb₁.2.2.2.2.2)] at hin
        rw [inRange_nat (Nat.le_of_lt hb₂.2.2.2.2.2)] at hin'
        unfold Apart at hap
        omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {stop : MachineState → Prop}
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

/-- **A claim's ghost run is its confined walk in the machine** (see the module's docstring), where it reads the shared blocks `H` as bytes of its own. -/
theorem ghost_alloc {Q : MachineState → Prop} {g : MachineState}
    (h : Eventually (ClaimStep rt S tb R W (fun _ ↦ False) H m) Q g) : ∀ (bs : List (BitVec 64 × Nat)) (st : MachineState), Sim S tb R W (fun _ ↦ False) m g st (bs ++ H) →
      ∃ k, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m Q) k bs st := by
  have hE : ∀ bs st d', Stands S tb R W (fun _ ↦ False) H m Q bs st → (∀ q, AllocRd S (fun q ↦ R q ∨ InWords H q) W m bs q → d'.get? q = st.data.dmem.get? q) →
      Stands S tb R W (fun _ ↦ False) H m Q bs ⟨{ st.data with dmem := d' }, st.pc⟩ := fun bs st d' ⟨g, hs, hq⟩ hd ↦ ⟨g, hs.others fun q hq ↦ hd q (allocRd_shared.mpr hq), hq⟩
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
      obtain ⟨K, hK⟩ := state_bdd (fun st' k ↦ Stands S tb R W (fun _ ↦ False) H m mid bs st' →
        AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m Q) k bs st')
        (fun st' k j h h' ↦ .more hE j k bs st' (h h')) fun st' ↦ by
          by_cases h' : Stands S tb R W (fun _ ↦ False) H m mid bs st'
          · obtain ⟨g', hs', hm⟩ := h'
            obtain ⟨k, hk⟩ := ih g' hm bs st' hs'
            exact ⟨k, fun _ ↦ hk⟩
          · exact ⟨0, fun h ↦ absurd h h'⟩
      refine ⟨K, .run (.step _ _ hr fun st' ⟨d₁, hf, hm⟩ ↦ ?_)⟩
      obtain ⟨hs', hran, -⟩ := hs.step hf
      exact .done _ (.inr ⟨hran, hK st' ⟨_, hs', hm⟩⟩)
    · obtain ⟨f, hcall⟩ := hstep.lift hs
      obtain ⟨K, hK⟩ := (state_bdd.prod Bdd.bool) (fun x k ↦ Stands S tb R W (fun _ ↦ False) H m mid (f x.1 x.2) x.1 →
        AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m Q) k (f x.1 x.2) x.1)
        (fun x k j h h' ↦ .more hE j k _ x.1 (h h')) fun x ↦ by
          by_cases h' : Stands S tb R W (fun _ ↦ False) H m mid (f x.1 x.2) x.1
          · obtain ⟨g', hs', hm⟩ := h'
            obtain ⟨k, hk⟩ := ih g' hm _ x.1 hs'
            exact ⟨k, fun _ ↦ hk⟩
          · exact ⟨0, fun h ↦ absurd h h'⟩
      refine ⟨K + 1, ?_⟩
      rw [AllocGo]
      refine .done _ (.inr ⟨.refl _, hcall.mono fun bs' st' h' ↦ ⟨trivial, ?_⟩⟩)
      obtain ⟨⟨i, rfl⟩, h'⟩ := h'
      obtain ⟨g', h1, h2, -⟩ := h' fun _ _ _ _ h ↦ h
      exact hK (st', i) ⟨g', h1, h2⟩

/-! ## The executor's steps and the contracts under `ClaimStep` -/

/-- A step within the claim's bytes is one of the ghost run: the executor's `hlift`. -/
theorem ghost_lift {s : MachineState} {P : MachineState → Prop} (h : Sym.step1Acc (GRd S R W m s.data.dmem) (GWr S W H m s.data.dmem) Host.exe s P) :
    ClaimStep rt S tb R W X H m s P :=
  .inl (.inl (Sym.step1Acc_iff.mp h))

/-- **`malloc`'s contract in the ghost run**, with stack of the claim's. -/
theorem ghost_malloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) : SpecR (ClaimStep rt S tb R W X H m) (Kraken.label! "malloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W X m) S' σ m₁ ∧ 0 < (reg m₁ .rdi).toNat ∧ CallRule m₁) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ (∃ σ', Allocated (ghostRt rt S tb R W X m) S' σ σ' m₁ m' (reg m' .rax) (reg m₁ .rdi).toNat
      (MallocAligned (reg m₁ .rdi).toNat) Host.refuses) ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.malloc hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`calloc`'s.** -/
theorem ghost_calloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) : SpecR (ClaimStep rt S tb R W X H m) (Kraken.label! "calloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W X m) S' σ m₁ ∧ 0 < (reg m₁ .rdi).toNat * (reg m₁ .rsi).toNat ∧ CallRule m₁) ∧
      ∀ q, scratchRet m₁ S' q → scratchRet m S q)
    (fun m₁ m' ↦ CallocPost (ghostRt rt S tb R W X m) S' σ m₁ m' Host.refuses ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.calloc hb h.2 rfl h.1 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`realloc`'s**, of a live block. -/
theorem ghost_realloc {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) (n0 : Nat) : SpecR (ClaimStep rt S tb R W X H m) (Kraken.label! "realloc")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W X m) S' σ m₁ ∧ (reg m₁ .rdi, n0) ∈ σ.live ∧ 0 < (reg m₁ .rsi).toNat ∧ CallRule m₁) ∧
      (∀ q, scratchRet m₁ S' q → scratchRet m S q) ∧ (reg m₁ .rdi, n0) ∉ H)
    (fun m₁ m' ↦ let p := reg m₁ .rdi; let n := (reg m₁ .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost (ghostRt rt S tb R W X m) S' σ σ' (fun _ ↦ False) m₁ m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
        (q ≠ 0 ∧ RtPostRel (ghostRt rt S tb R W X m) S' σ σ' (InRange p n0) (InRange p n0) m₁ m' ∧
          Handed S' σ σ' (InRange p n0) m₁ m' q n ∧ MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m₁.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m₁ m') ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.realloc hb h.2.1 rfl h.1 h.2.2 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`posix_memalign`'s**, which writes its result's word on the claim's stack. -/
theorem ghost_posix_memalign {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) : SpecR (ClaimStep rt S tb R W X H m) (Kraken.label! "posix_memalign")
    (fun m₁ ↦ (PosixMemalignPre (ghostRt rt S tb R W X m) S' σ m₁ ∧ CallRule m₁) ∧
      (∀ q, scratchRet m₁ S' q → scratchRet m S q) ∧ ∀ q, InRange (reg m₁ .rdi) 8 q → scratchRet m S q)
    (fun m₁ m' ↦ PosixMemalignBack (ghostRt rt S tb R W X m) S' σ m₁ m' ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.memalign hb h.2.1 rfl h.1 h.2.2 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **`free`'s**, of a live block. -/
theorem ghost_free {S' : Nat} (hb : rt.budget ≤ S') (σ : RtState) (n : Nat) : SpecR (ClaimStep rt S tb R W X H m) (Kraken.label! "free")
    (fun m₁ ↦ (RtPre (ghostRt rt S tb R W X m) S' σ m₁ ∧ (reg m₁ .rdi, n) ∈ σ.live ∧ CallRule m₁) ∧
      (∀ q, scratchRet m₁ S' q → scratchRet m S q) ∧ (reg m₁ .rdi, n) ∉ H)
    (fun m₁ m' ↦ FreePost (ghostRt rt S tb R W X m) S' σ n m₁ m' ∧ m'.df = false) :=
  fun _ h ↦ .step _ _ (.inr (.free hb h.2.1 rfl h.1 h.2.2 fun _ h ↦ h)) fun _ h ↦ .done _ h

/-- **The ghost run's first state**, from a claim's entry `st`: the claim holds no block and reads the shared blocks `H`. Its bytes are data memory off the hole. -/
theorem ghost_start {st : MachineState} (hb : ∀ q, GBase S R W X m q → (st.data.dmem.get? q).isSome) (hh : ∀ q, GBase S R W X m q → ¬ InHole q)
    (hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)
    (hH : ∀ b ∈ H, Mapped st.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 56 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hHp : H.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hHo : ∀ q, InWords H q → ¬ InHole q ∧ ¬ GBase S R W X m q) (hHg : ∀ b ∈ H, GotApart b.1 b.2) :
    ∃ (g : DataMem) (σ : RtState), Sim S tb R W X m ⟨{ st.data with dmem := g }, st.pc⟩ st ([] ++ H) ∧ RtAt (ghostRt rt S tb R W X m) σ g ∧ σ.live = H ∧
      ∀ q, GBase S R W X m q ∨ InWords H q → g.get? q = st.data.dmem.get? q := by
  classical
  obtain ⟨g, hg⟩ := exists_mem fun q ↦ if InHole q then some (markByte H q) else if GBase S R W X m q ∨ InWords H q then st.data.dmem.get? q else some 0
  have hgb : ∀ q, GBase S R W X m q ∨ InWords H q → g.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rw [hg, ite_eq_right (hq.elim (hh q) fun h ↦ (hHo q h).1), ite_eq_left hq]
  let σ : RtState := ⟨fun q ↦ ¬ GBase S R W X m q ∧ ¬ InWords H q, H, fun i ↦ if i = 0 then tb else 0, fun _ ↦ 0, fun _ ↦ 0⟩
  have hi : GInv S tb R W X m σ g :=
    ⟨fun q ↦ .rfl, fun q hq ↦ ⟨fun h ↦ hh q h hq, fun h ↦ (hHo q h).1 hq⟩, fun q hq h ↦ (hHo q h).2 hq, fun q hq ↦ by rw [hg, ite_eq_left hq],
      fun q ho ↦ by
        by_cases hq : InHole q
        · rw [hg, ite_eq_left hq]; rfl
        · rw [hg, ite_eq_right hq, ite_eq_right (not_or.mpr ho)]; rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hla : LiveApart σ g := ⟨fun b hb i hi ho ↦ ho.2 ⟨b, hb, inRange_at _ hi⟩, hHp, fun b hb ↦ ⟨fun i hi ↦ by
    rw [hgb _ (.inr ⟨b, hb, inRange_at _ hi⟩)]; exact (hH b hb).1 i hi, (hH b hb).2⟩⟩
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, GBase S R W X m (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ .inr (.inl ⟨l, hl, inRange_at _ hi⟩)
  refine ⟨g, σ, ⟨rfl, rfl, fun q hq ↦ (hgb q ((allocRd_iff.mp hq).imp_left .inl)).symm, fun q hq ↦ ?_, σ, hi, hla, .refl _⟩,
    ⟨hi, hla, fun l hl ↦ ⟨⟨fun i hi ↦ ?_, ?_⟩, (hgot l hl).2, fun i hi ho ↦ ho.1 (got l hl i hi)⟩, hHg, hgp⟩, rfl, hgb⟩
  · show (g.get? q).isSome
    rw [hgb q (.inl hq)]
    exact hb q hq
  · rw [hgb _ (.inl (got l hl i hi))]
    exact (hgot l hl).1.1 i hi
  · rw [← (hgot l hl).1.2]
    unfold wordOf
    exact congrArg List.sum (List.map_congr_left fun i hi ↦ by rw [hgb _ (.inl (got l hl i (List.mem_range.mp hi)))])

end

end

#guard_axioms ghost_alloc
#guard_axioms ghost_start

end ProverAsm.Runtime
