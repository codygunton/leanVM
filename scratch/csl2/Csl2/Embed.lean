import Csl2.TsoMem
import Csl2.Run

/-!
# CSL trial 2, step 1: are the runs of our store-buffer machine runs of MachCSL's history machine?

`HM` is MachCSL's memory machine lifted off RISC-V: the RAM cases of `MachCSL.Lang.evStep` (plain load at a view
between the floor and the top, store appended at the top, fence per `fencePost`, and an AMO with acquire as one
locked read-modify-write), one-byte accesses, on the lifted `Csl2.TsoMem` (MachCSL's `TsoMem.lean` minus its
RISC-V barrier and access kinds). `Toy.arch` is an instance of OUR `Arch` (the verbatim `Run.lean`) whose entries
are the x86 instance's `Ent` with its `Ent.Pass`, verbatim.

Results:
- `ours_mp` / `issue_time_fails`: a run of ours in which thread 3 reads B new, fences, reads A old, with thread 1's
  store to A issued BEFORE thread 2's store to B (and flushed after). Step by step (store appended at the issuing
  step), HM has no such trace: the fence's acquire lifts the floor past every issued store.
- `ours_sb` / `drain_only_fails`: mapping `mfence` to a fence that only drains fails the same way: the drain lifts
  the floor past the thread's own store, issued after another thread's store still buffered.
- `ours_rmw` / `rmw_fails`: a locked read-modify-write reads HM's top, which holds another thread's buffered store.
- `ours_fwd` / `flush_time_fails`: appending at the flush instead breaks store forwarding: thread 1 reads its own
  buffered store, which HM does not yet hold.
- `ours_nt` / `streaming_fails`: with a streaming store, no interleaving at all of HM runs the same per-thread
  events: HM gives one hart's stores increasing timestamps in program order, `Ent.Pass` lets the later plain store
  land first.
-/

namespace Csl2

/-! ## MachCSL's memory machine, lifted -/

/-- The memory part of MachCSL's `MState`: byte histories, the author log, each hart's floor and read side. -/
structure HM where
  mem : PAddr → Hist
  log : List Agent
  tv : Agent → Nat
  hr : Agent → HRead

abbrev HM.top (σ : HM) : Nat := σ.log.length

def upd {β : Type} (f : Agent → β) (h : Agent) (x : β) : Agent → β := fun c => if c = h then x else f c

def updA (f : PAddr → Hist) (a : PAddr) (x : Hist) : PAddr → Hist := fun b => if b = a then x else f b

/-- The events of a hart, one byte each (x86: `mov` store, `mov` load, `mfence` = `fence true true`, a locked
read-modify-write). -/
inductive Ev where
  | st (a : PAddr) (v : BitVec 8)
  | ld (a : PAddr) (v : BitVec 8)
  | fence (drain acq : Bool)
  | rmw (a : PAddr) (old new : BitVec 8)

/-- `MState.store`, one byte, no reservation: appended at the top, no view moves. -/
def HM.store (σ : HM) (h : Agent) (a : PAddr) (v : BitVec 8) : HM :=
  { σ with mem := updA σ.mem a (⟨σ.top + 1, h, v⟩ :: σ.mem a), log := σ.log ++ [h],
           hr := upd σ.hr h (σ.hr h).clearAcq }

/-- One event of hart `h` (`evStep`'s RAM cases). -/
inductive HStep : HM → Agent → Ev → HM → Prop
  | st {σ h a v} : HStep σ h (.st a v) (σ.store h a v)
  | ld {σ h a v} (tvn : Nat) : σ.tv h ≤ tvn → tvn ≤ σ.top → (σ.hr h).coh a ≤ tvn →
      Hist.read h tvn (σ.mem a) = some v →
      HStep σ h (.ld a v) { σ with hr := upd σ.hr h ((σ.hr h).afterLoad a 1 tvn) }
  | fence {σ h d q} : HStep σ h (.fence d q)
      { σ with tv := upd σ.tv h (fencePost d q (σ.tv h) (σ.hr h).rv (ownPub h σ.log)) }
  | rmw {σ h a o w} : Hist.top (σ.mem a) = some o →
      HStep σ h (.rmw a o w) { σ.store h a w with tv := upd σ.tv h (σ.top + 1) }

/-- A trace of events, in order. -/
inductive HTrace : HM → List (Agent × Ev) → HM → Prop
  | nil (σ : HM) : HTrace σ [] σ
  | cons {σ σ' σ'' : HM} {h : Agent} {e : Ev} {tr : List (Agent × Ev)} :
      HStep σ h e σ' → HTrace σ' tr σ'' → HTrace σ ((h, e) :: tr) σ''

/-- Every byte 0 at timestamp 0, every view 0. -/
def σ0 : HM := ⟨fun _ => [⟨0, 0, 0⟩], [], fun _ => 0, fun _ => HRead.zero⟩

def A_ : PAddr := 0
def B_ : PAddr := 64

/-- A load by `h` (no author of `a`'s entries) that reads the value of the entry `e` and not of the older ones:
the view is at least `e`'s timestamp. -/
theorem read_new {h : Agent} {tvn : Nat} {e e0 : HEnt} (hne : e.tid ≠ h) (hv : e.v ≠ e0.v)
    (hr : Hist.read h tvn [e, e0] = some e.v) : e.t ≤ tvn := by
  by_cases hle : e.t ≤ tvn
  · exact hle
  · exfalso
    have hvis : e.visible h tvn = false := by simp [HEnt.visible, hle, hne]
    simp only [Hist.read, List.find?, hvis] at hr
    split at hr <;> simp_all

/-- **Step by step, appending at the issuing step, fails**: HM has no trace with the events of `ours_mp`, in its
order. -/
theorem issue_time_fails :
    ¬ ∃ σ, HTrace σ0 [(1, .st A_ 1), (2, .st B_ 1), (3, .ld B_ 1), (3, .fence true true), (3, .ld A_ 0)] σ := by
  rintro ⟨σ, h⟩
  cases h with | cons h1 h => ?_
  cases h1
  cases h with | cons h2 h => ?_
  cases h2
  cases h with | cons h3 h => ?_
  cases h3 with | ld tvn _ _ _ hrd => ?_
  have h2le : 2 ≤ tvn := by
    have := read_new (h := 3) (tvn := tvn) (e := ⟨2, 2, 1⟩) (e0 := ⟨0, 0, 0⟩) (by decide) (by decide)
    apply this
    simpa [HM.store, HM.top, updA, σ0, A_, B_] using hrd
  cases h with | cons h4 h => ?_
  cases h4
  cases h with | cons h5 h => ?_
  cases h5 with | ld tvn' hle _ _ hrd' => ?_
  simp [upd, HM.store, HM.top, σ0, fencePost, HRead.afterLoad, HRead.clearAcq, HRead.zero] at hle
  have : (1 : Nat) ≤ tvn' := by omega
  simp [HM.store, HM.top, updA, σ0, A_, B_, Hist.read, HEnt.visible, this] at hrd'

/-- **Appending at the flush fails**: thread 1's load of its own buffered store (`ours_fwd`) is no HM event while
the store is not yet appended. -/
theorem flush_time_fails : ¬ ∃ σ, HTrace σ0 [(1, .ld A_ 1)] σ := by
  rintro ⟨σ, h⟩
  cases h with | cons h1 _ => ?_
  cases h1 with | ld tvn _ _ _ hrd => ?_
  simp [σ0, Hist.read, HEnt.visible] at hrd

/-- **A fence that only drains fails too** (`ours_sb`): hart 3's drain lifts its floor past its own store to C,
hence past hart 1's earlier, still buffered, store to A. -/
theorem drain_only_fails :
    ¬ ∃ σ, HTrace σ0 [(1, .st A_ 1), (3, .st B_ 1), (3, .fence true false), (3, .ld A_ 0)] σ := by
  rintro ⟨σ, h⟩
  cases h with | cons h1 h => ?_
  cases h1
  cases h with | cons h2 h => ?_
  cases h2
  cases h with | cons h3 h => ?_
  cases h3
  cases h with | cons h4 h => ?_
  cases h4 with | ld tvn hle _ _ hrd => ?_
  simp [upd, HM.store, HM.top, σ0, fencePost, ownPub, ownPubAux] at hle
  have : (1 : Nat) ≤ tvn := by omega
  simp [HM.store, HM.top, updA, σ0, A_, B_, Hist.read, HEnt.visible, this] at hrd

/-- **A locked read-modify-write fails** (`ours_rmw`): it reads the top of the order, which holds hart 1's store
still in its buffer. -/
theorem rmw_fails : ¬ ∃ σ, HTrace σ0 [(1, .st A_ 1), (2, .rmw A_ 0 1)] σ := by
  rintro ⟨σ, h⟩
  cases h with | cons h1 h => ?_
  cases h1
  cases h with | cons h2 h => ?_
  cases h2 with | rmw ht => ?_
  simp [HM.store, HM.top, updA, σ0, A_, Hist.top] at ht

/-! ## No interleaving: a streaming store -/

/-- `tr` interleaves hart 1's events `p` and hart 3's events `q`. -/
inductive Interleave : List (Agent × Ev) → List Ev → List Ev → Prop
  | nil : Interleave [] [] []
  | l {tr p q e} : Interleave tr p q → Interleave ((1, e) :: tr) (e :: p) q
  | r {tr p q e} : Interleave tr p q → Interleave ((3, e) :: tr) p (e :: q)

/-- A load of B that reads 1 while B's history is the initial one. -/
theorem ld_init {σ σ' : HM} {h : Agent} {a : PAddr} (hm : σ.mem a = [⟨0, 0, 0⟩]) :
    ¬ HStep σ h (.ld a 1) σ' := by
  intro hs
  cases hs with | ld tvn _ _ _ hrd => ?_
  simp [hm, Hist.read, HEnt.visible] at hrd

/-- **With a streaming store, no interleaving**: in every interleaving of hart 1's `st A 1; st B 1` (the first a
streaming store on x86, `ours_nt`) and hart 3's `ld B = 1; mfence; ld A = 0`, HM is stuck. -/
theorem streaming_fails (tr : List (Agent × Ev))
    (hi : Interleave tr [.st A_ 1, .st B_ 1] [.ld B_ 1, .fence true true, .ld A_ 0]) :
    ¬ ∃ σ, HTrace σ0 tr σ := by
  rintro ⟨σ, h⟩
  -- every interleaving in which hart 3's load of B comes before hart 1's store to B is stuck at that load
  rcases hi with _ | ⟨hi⟩ | ⟨hi⟩
  · -- hart 1 first: st A
    cases h with | cons s1 h => ?_
    cases s1
    rcases hi with _ | ⟨hi⟩ | ⟨hi⟩
    · -- st B
      cases h with | cons s2 h => ?_
      cases s2
      rcases hi with _ | ⟨hi⟩ | ⟨hi⟩
      cases h with | cons s3 h => ?_
      cases s3 with | ld tvn _ _ _ hrd => ?_
      have h2le : 2 ≤ tvn := by
        have := read_new (h := 3) (tvn := tvn) (e := ⟨2, 1, 1⟩) (e0 := ⟨0, 0, 0⟩) (by decide) (by decide)
        apply this
        simpa [HM.store, HM.top, updA, σ0, A_, B_] using hrd
      rcases hi with _ | ⟨hi⟩ | ⟨hi⟩
      cases h with | cons s4 h => ?_
      cases s4
      rcases hi with _ | ⟨hi⟩ | ⟨hi⟩
      cases h with | cons s5 h => ?_
      cases s5 with | ld tvn' hle _ _ hrd' => ?_
      simp [upd, HM.store, HM.top, σ0, fencePost, HRead.afterLoad, HRead.clearAcq, HRead.zero] at hle
      have : (1 : Nat) ≤ tvn' := by omega
      simp [HM.store, HM.top, updA, σ0, A_, B_, Hist.read, HEnt.visible, this] at hrd'
    · -- ld B before st B
      cases h with | cons s2 _ => ?_
      exact ld_init (by simp [HM.store, updA, σ0, A_, B_]) s2
  · -- ld B first
    cases h with | cons s1 _ => ?_
    exact ld_init (by simp [σ0]) s1

/-! ## Our machine: the same events in runs of `Run.lean` -/

namespace Toy

open ProverAsm.Threads

/-- The x86 instance's entry (`X64.Ent`), verbatim. -/
structure Ent where
  bytes : List (BitVec 64 × Option UInt8)
  nt : Bool
  fence : Bool
  deriving DecidableEq

/-- `X64.Ent.Pass`, verbatim. -/
def Ent.Pass (a e : Ent) : Prop :=
  a.fence = false ∧ (e.fence = false ∨ e.nt = true) ∧ (a.nt = true ∨ e.nt = true) ∧
    ∀ x ∈ a.bytes, ∀ y ∈ e.bytes, x.1 ≠ y.1

abbrev Mem := BitVec 64 → Option UInt8

/-- `X64.Ent.apply`, on a memory that is a function. -/
def Ent.apply (m : Mem) (e : Ent) : Mem := e.bytes.foldl (fun m x q => if q = x.1 then x.2 else m q) m

inductive Op where
  | st (a : BitVec 64) (v : UInt8) (nt : Bool)
  | ld (a : BitVec 64)
  | mf
  | xchg (a : BitVec 64) (v : UInt8)
  deriving DecidableEq

structure TL where
  prog : List Op
  regs : List (Option UInt8)

/-- The one-thread machine: a store gives one entry (streaming or not), a load pushes the byte it sees. -/
def next (l : TL) (m : Mem) : TL × List Ent :=
  match l.prog with
  | [] => (l, [])
  | .st a v nt :: r => (⟨r, l.regs⟩, [⟨[(a, some v)], nt, false⟩])
  | .ld a :: r => (⟨r, m a :: l.regs⟩, [])
  | .mf :: r => (⟨r, l.regs⟩, [])
  | .xchg a v :: r => (⟨r, m a :: l.regs⟩, [⟨[(a, some v)], false, false⟩])

/-- Draining: `mfence` and `xchg` with memory. -/
def drains : Option Op → Bool
  | some .mf => true
  | some (.xchg _ _) => true
  | _ => false

/-- An instance of our `Arch`, with x86's entries and `pass`; `mfence` and `xchg` drain. -/
abbrev arch : Arch TL Mem Ent Unit where
  apply := Ent.apply
  pass := Ent.Pass
  step _ g s P := s.1.prog ≠ [] ∧ P g (next s.1 s.2)
  ready _ _ := True
  direct l := drains l.prog.head? = true
  wait _ := none
  wake _ := none
  word _ _ := 0
  spawn _ _ _ _ _ _ := False
  now _ _ _ := false
  gives _ _ _ := False

theorem moves {tb : BitVec 64} {l : TL} {m : Mem} (h : l.prog ≠ []) :
    Moves arch tb () (l, m) () ((next l m).1, (next l m).2) :=
  ⟨⟨h, trivial⟩, fun _ hP => hP.2⟩

/-- Threads 1, 2, 3 with their programs, every byte 0, every buffer empty. -/
def S0 (p1 p2 p3 : List Op) : Sys TL Mem Ent Unit :=
  ⟨fun _ => some 0,
   fun k => if k = 1 then some ⟨⟨p1, []⟩, 0, .run⟩ else if k = 2 then some ⟨⟨p2, []⟩, 0, .run⟩ else
     if k = 3 then some ⟨⟨p3, []⟩, 0, .run⟩ else none,
   fun _ => [], ()⟩

def a0 : BitVec 64 := 0
def b0 : BitVec 64 := 64

instance (a e : Ent) : Decidable (Ent.Pass a e) := by unfold Ent.Pass; infer_instance

/-- The older groups' condition of `Flush.pass`, from a decidable form. -/
theorem pass_of_take {l : List (List Ent)} {k : Nat} {e : Ent} (h : ∀ g ∈ l.take k, ∀ a ∈ g, Ent.Pass a e) :
    ∀ k' < k, ∀ g', l[k']? = some g' → ∀ a ∈ g', arch.pass a e := by
  intro k' hk g' hg a ha
  refine h g' (List.mem_of_getElem? (i := k') ?_) a ha
  rw [List.getElem?_take]
  simp [hk, hg]

theorem nogive {i : Nat} {S : Sys TL Mem Ent Unit} :
    ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ arch.gives S.lib () e := fun _ _ _ _ h => h

/-- **`ours_mp`**: thread 1 stores A (buffered), thread 2 then stores B (buffered), thread 2's store lands, thread 3
loads B (1), `mfence`, loads A (0): thread 1's store to A, issued first, is still in its buffer. -/
theorem ours_mp : ∃ S, Reach arch (S0 [.st a0 1 false] [.st b0 1 false] [.ld b0, .mf, .ld a0]) S ∧
    (S.thr 3).map (·.st.regs) = some [some 0, some 1] ∧ S.buf 1 = [[⟨[(a0, some 1)], false, false⟩]] := by
  have r1 := Reach.tail 1 (.refl (S0 [.st a0 1 false] [.st b0 1 false] [.ld b0, .mf, .ld a0])) (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide)
    (moves (by decide)) nogive)
  have r2 := Reach.tail 2 r1 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  have r3 := Reach.flush 2 r2 (Flush.head (A := arch) (by decide))
  have r4 := Reach.tail 3 r3 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  have r5 := Reach.tail 3 r4 (Step.execD (A := arch) rfl rfl rfl (by simp) rfl rfl (moves (by decide)) rfl)
  have r6 := Reach.tail 3 r5 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  exact ⟨_, r6, by decide, by decide⟩

/-- **`ours_fwd`**: thread 1 stores A (buffered) and loads it back: 1, by forwarding, while memory holds 0. -/
theorem ours_fwd : ∃ S, Reach arch (S0 [.st a0 1 false, .ld a0] [] []) S ∧
    (S.thr 1).map (·.st.regs) = some [some 1] ∧ S.mem a0 = some 0 := by
  have r1 := Reach.tail 1 (.refl (S0 [.st a0 1 false, .ld a0] [] [])) (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide)
    (moves (by decide)) nogive)
  have r2 := Reach.tail 1 r1 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  exact ⟨_, r2, by decide, by decide⟩

/-- **`ours_nt`**: thread 1 makes a streaming store to A, then a plain store to B; the store to B lands first
(`Flush.pass`, `Ent.Pass`); thread 3 loads B (1), `mfence`, loads A (0). -/
theorem ours_nt : ∃ S, Reach arch (S0 [.st a0 1 true, .st b0 1 false] [] [.ld b0, .mf, .ld a0]) S ∧
    (S.thr 3).map (·.st.regs) = some [some 0, some 1] := by
  have r1 := Reach.tail 1 (.refl (S0 [.st a0 1 true, .st b0 1 false] [] [.ld b0, .mf, .ld a0])) (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide)
    (moves (by decide)) nogive)
  have r2 := Reach.tail 1 r1 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  have r3 := Reach.flush 1 r2 (Flush.pass (A := arch) 1 0 rfl rfl (pass_of_take (by decide)))
  have r4 := Reach.tail 3 r3 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  have r5 := Reach.tail 3 r4 (Step.execD (A := arch) rfl rfl rfl (by simp) rfl rfl (moves (by decide)) rfl)
  have r6 := Reach.tail 3 r5 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  exact ⟨_, r6, by decide⟩

/-- **`ours_sb`**: thread 1 stores A (buffered); thread 3 stores B, its store lands, `mfence`, loads A: 0. -/
theorem ours_sb : ∃ S, Reach arch (S0 [.st a0 1 false] [] [.st b0 1 false, .mf, .ld a0]) S ∧
    (S.thr 3).map (·.st.regs) = some [some 0] ∧ S.buf 1 ≠ [] := by
  have r1 := Reach.tail 1 (.refl (S0 [.st a0 1 false] [] [.st b0 1 false, .mf, .ld a0]))
    (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide)) nogive)
  have r2 := Reach.tail 3 r1 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  have r3 := Reach.flush 3 r2 (Flush.head (A := arch) (by decide))
  have r4 := Reach.tail 3 r3 (Step.execD (A := arch) rfl rfl rfl (by simp) rfl rfl (moves (by decide)) rfl)
  have r5 := Reach.tail 3 r4 (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide))
    nogive)
  exact ⟨_, r5, by decide, by decide⟩

/-- **`ours_rmw`**: thread 1 stores A (buffered); thread 2's `xchg` on A reads 0. -/
theorem ours_rmw : ∃ S, Reach arch (S0 [.st a0 1 false] [.xchg a0 1] []) S ∧
    (S.thr 2).map (·.st.regs) = some [some 0] := by
  have r1 := Reach.tail 1 (.refl (S0 [.st a0 1 false] [.xchg a0 1] []))
    (Step.exec (A := arch) rfl rfl rfl rfl trivial (by decide) (moves (by decide)) nogive)
  have r2 := Reach.tail 2 r1 (Step.execD (A := arch) rfl rfl rfl (by simp) rfl rfl (moves (by decide)) rfl)
  exact ⟨_, r2, by decide⟩

end Toy

end Csl2
