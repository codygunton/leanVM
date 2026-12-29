module

public import ProverX64V3Clmul.Runtime.Ghost.OnceStart
public import ProverX64V3Clmul.Runtime.Ghost.Bound
import ProverAsm.Heavy

/-!
# The claims' walks from the walk of each claim (x86-64)

- `OnceGo.stops`: a walk whose end may be a stop;
- `ClaimRunOnce.of_go`: a walk for each claim and each entry memory, with its own number of segment ends, gives `ClaimRunOnce` with one number for each claim, for all
  memories at the dispatch's start: the machine has finitely many states.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Host] {O : OnceCell} {rt : Runtime} {S : Nat}

section
variable {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {stop : MachineState → Prop} {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **A walk whose end is a stop or another end.** -/
theorem OnceGo.stops (hE : ∀ bs st, End bs st → stop st ∨ End' bs st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState),
    OnceGo O rt S tb R W m stop End k bs md st → OnceGo O rt S tb R W m stop End' k bs md st
  | 0, bs, md, st, h => by
    rw [OnceGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.elim .inl fun h1 ↦ (hE bs st1 h1.2.2).imp_right fun h2 ↦ ⟨h1.1, h1.2.1, h2⟩
  | k + 1, bs, md, st, h => by
    rw [OnceGo] at *
    refine Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ ?_)
    cases h2 with
    | alloc h => exact .alloc (h.mono fun bs' st' h3 ho hb ↦ OnceGo.stops hE k bs' md st' (h3 ho hb))
    | cell h => exact .cell (h.mono fun bs' md' st' h3 ↦ OnceGo.stops hE k bs' md' st' h3)

end

/-- **`ClaimRunOnce` from a walk for each claim and each entry**, for all memories `E` at the dispatch's start (see the module's docstring). `hQ`: the claim's fact reads
its bytes and its blocks. -/
theorem ClaimRunOnce.of_go {T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {E : DataMem → Prop}
    (hQ : ∀ c bs d d', ClaimOf T job.tasks c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d')
    (h : ∀ e, E e → ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m → GotSeen m S →
      (ids → NumSeen S J (tbs c.worker) c.worker m) → (∀ q, J q → (m.dmem.get? q).isSome) → HoleUnmapped m.dmem → (∀ q, R c q ∨ W c q → m.dmem.get? q = e.get? q) →
      ∃ k, OnceGo O rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (W c) m stop (OnceEnd Q c m) k [] .closed ⟨m, job.entry⟩) :
    ∃ N : Claim → Nat, ∀ e, E e → ClaimRunOnce O rt S T tbs ids job cell J R W Q N stop e := by
  have one : ∀ c, ∃ K, ∀ m : MachineData, (ClaimOf T job.tasks c ∧ ∃ e, E e ∧ ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m ∧ GotSeen m S ∧
      (ids → NumSeen S J (tbs c.worker) c.worker m) ∧ (∀ q, J q → (m.dmem.get? q).isSome) ∧ HoleUnmapped m.dmem ∧ ∀ q, R c q ∨ W c q → m.dmem.get? q = e.get? q) →
      OnceGo O rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (W c) m stop (OnceEnd Q c m) K [] .closed ⟨m, job.entry⟩ := fun c ↦ by
    have hE : ∀ m, ClaimOf T job.tasks c → ∀ bs st d', OnceEnd Q c m bs st →
        (∀ q, AllocRd S (RdNum ids (tbs c.worker) (R c)) (W c) m bs q → d'.get? q = st.data.dmem.get? q) → OnceEnd Q c m bs ⟨{ st.data with dmem := d' }, st.pc⟩ :=
      fun m hc bs st d' h hd ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hQ c bs _ _ hc h.2.2.2.2 fun q hq ↦ hd q (by
        rcases hq with hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inr (.inr hq))))⟩
    have hb : Bdd MachineData := state_bdd.surj (·.data) fun d ↦ ⟨⟨d, 0⟩, rfl⟩
    refine hb (fun m k ↦ _ → OnceGo O rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (W c) m stop (OnceEnd Q c m) k [] .closed ⟨m, job.entry⟩)
      (fun m k j h h' ↦ .more (hE m h'.1) j k _ _ _ (h h')) fun m ↦ ?_
    by_cases h' : ClaimOf T job.tasks c ∧ ∃ e, E e ∧ ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m ∧ GotSeen m S ∧
      (ids → NumSeen S J (tbs c.worker) c.worker m) ∧ (∀ q, J q → (m.dmem.get? q).isSome) ∧ HoleUnmapped m.dmem ∧ ∀ q, R c q ∨ W c q → m.dmem.get? q = e.get? q
    · obtain ⟨hc, e, he, h1, h2, h3, h4, h5, h6⟩ := id h'
      exact (h e he c hc m h1 h2 h3 h4 h5 h6).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h h'⟩
  choose N hN using one
  exact ⟨N, fun e he c hc m h1 h2 h3 h4 h5 h6 ↦ hN c m ⟨hc, e, he, h1, h2, h3, h4, h5, h6⟩⟩

end

#guard_axioms ClaimRunOnce.of_go

end ProverAsm.Runtime
