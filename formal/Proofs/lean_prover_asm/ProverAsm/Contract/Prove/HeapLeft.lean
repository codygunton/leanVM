module

public import ProverAsm.Contract.Prove.HoldReturn
import ProverX64V3Clmul.Shim.ProgramNew.Kit
import ProverAsm.Heavy

/-!
# What an error return of `leanvm_prover_prove` leaves on the heap (x86-64)

- `OnlyTables`: the live blocks after a call are those before it and, if the call built `TABLES`, its buffers;
- `ReturnKept.tables`: so it is at a return before `cpu::prove`'s call;
- **`OnlyTables.calls`**: after any number of such calls, with the caller's own steps between them, the live blocks are the caller's and at most the two buffers of `TABLES`;
- `OnlyTables.calls_length`: if the caller's own steps leave its list of blocks, that list has grown by at most two.
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)

public section

/-- **The live blocks `l'` after a call are those before it, `l`, each once, and `TABLES`' buffers if the call built it.** `d`, `d'`: the memory before and after. `gPowBlocks` is empty where
`TABLES` is not built. -/
@[expose] def OnlyTables [Kraken.Labels] (l l' : List HeapBlock) (d d' : DataMem) : Prop :=
  ∃ new : List HeapBlock, l'.Perm (new ++ l) ∧
    ((new = [] ∧ gPowBlocks d' = gPowBlocks d) ∨ (gPowBlocks d = [] ∧ new.Nodup ∧ ∀ c, c ∈ new ↔ c ∈ gPowBlocks d'))

section
variable [Kraken.Labels] {l l' : List HeapBlock} {d d' : DataMem}

/-- `TABLES` has at most two buffers. -/
theorem gPowBlocks_length (d : DataMem) : (gPowBlocks d).length ≤ 2 := by
  unfold gPowBlocks
  dsimp only
  split <;> simp

theorem OnlyTables.of (hl : l.Nodup) (hl' : l'.Nodup) (hold : ∀ c ∈ l, c ∈ l') (hnew : ∀ c ∈ l', c ∈ l ∨ c ∈ gPowBlocks d')
    (hT : gPowBlocks d' = gPowBlocks d ∨ gPowBlocks d = [] ∧ ∀ c ∈ gPowBlocks d', c ∉ l) (hb : ∀ c ∈ gPowBlocks d, c ∈ l)
    (hb' : ∀ c ∈ gPowBlocks d', c ∈ l') : OnlyTables l l' d d' := by
  rcases hT with e | ⟨e, hn⟩
  · exact ⟨[], (List.perm_ext_iff_of_nodup hl' hl).mpr fun c ↦ ⟨fun hc ↦ (hnew c hc).elim id fun h ↦ hb c (e ▸ h), hold c⟩, .inl ⟨rfl, e⟩⟩
  · have hm : ∀ c, c ∈ l'.filter (· ∉ l) ↔ c ∈ gPowBlocks d' := fun c ↦ by
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h ↦ (hnew c h.1).resolve_left h.2, fun h ↦ ⟨hb' c h, hn c h⟩⟩
    refine ⟨l'.filter (· ∉ l), (List.perm_ext_iff_of_nodup hl' (List.nodup_append.mpr ⟨hl'.filter _, hl, fun a ha b hb' e' ↦ ?_⟩)).mpr fun c ↦ ?_,
      .inr ⟨e, hl'.filter _, hm⟩⟩
    · exact hn a ((hm a).mp ha) (e' ▸ hb')
    · rw [List.mem_append, hm]
      exact ⟨fun h ↦ (hnew c h).symm, fun h ↦ h.elim (hb' c) (hold c)⟩

/-- **After a number of calls**: `lin i`, `din i` are the live blocks and the memory at the entry of call `i`, `lout i`, `dout i` at its return; `own i` is the caller's part of the list at the
entry. `hcall`: each call leaves what `prove_error_leaks_nothing` says. `htab`: between two calls the caller leaves `TABLES` (`CallerKeeps.tables`). `hown`: what it frees and allocates there is in
its own part. Then the blocks that are live after call `n` are the caller's part and `new`: some of `TABLES`' buffers, each once, so at most two blocks, however many calls there were. -/
theorem OnlyTables.calls {lin lout own : Nat → List HeapBlock} {din dout : Nat → DataMem} (h0 : (lin 0).Perm (own 0)) (n : Nat)
    (hcall : ∀ i ≤ n, OnlyTables (lin i) (lout i) (din i) (dout i)) (htab : ∀ i < n, gPowBlocks (din (i + 1)) = gPowBlocks (dout i))
    (hown : ∀ i < n, ∀ new, (∀ c ∈ new, c ∈ gPowBlocks (dout i)) → (lout i).Perm (new ++ own i) → (lin (i + 1)).Perm (new ++ own (i + 1))) :
    ∃ new : List HeapBlock, (lout n).Perm (new ++ own n) ∧ new.Nodup ∧ (∀ c ∈ new, c ∈ gPowBlocks (dout n)) ∧ new.length ≤ 2 := by
  have step : ∀ i ≤ n, (∃ new : List HeapBlock, (lin i).Perm (new ++ own i) ∧ new.Nodup ∧ ∀ c ∈ new, c ∈ gPowBlocks (din i)) →
      ∃ new : List HeapBlock, (lout i).Perm (new ++ own i) ∧ new.Nodup ∧ ∀ c ∈ new, c ∈ gPowBlocks (dout i) := by
    rintro i hi ⟨new, h1, h2, h3⟩
    obtain ⟨new', h4, ⟨rfl, e⟩ | ⟨e, h5, h6⟩⟩ := hcall i hi
    · exact ⟨new, h4.trans h1, h2, fun c hc ↦ e ▸ h3 c hc⟩
    · obtain rfl : new = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦ by
        have := h3 c hc
        rw [e] at this
        exact List.not_mem_nil this
      exact ⟨new', h4.trans (h1.append_left new'), h5, fun c hc ↦ (h6 c).mp hc⟩
  have all : ∀ i ≤ n, ∃ new : List HeapBlock, (lin i).Perm (new ++ own i) ∧ new.Nodup ∧ ∀ c ∈ new, c ∈ gPowBlocks (din i) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨[], h0, List.nodup_nil, fun _ hc ↦ absurd hc List.not_mem_nil⟩
    | succ i ih =>
      intro hi
      obtain ⟨new, h1, h2, h3⟩ := step i (by omega) (ih (by omega))
      exact ⟨new, hown i hi new h3 h1, h2, fun c hc ↦ htab i hi ▸ h3 c hc⟩
  obtain ⟨new, h1, h2, h3⟩ := step n (Nat.le_refl _) (all n (Nat.le_refl _))
  exact ⟨new, h1, h2, h3, ((h2.subperm h3).length_le).trans (gPowBlocks_length _)⟩

/-- **The heap does not grow with the number of refused calls**: if the caller's steps between the calls leave the list of live blocks, it is longer after `n + 1` calls by at most two blocks. -/
theorem OnlyTables.calls_length {lin lout : Nat → List HeapBlock} {din dout : Nat → DataMem} (n : Nat)
    (hcall : ∀ i ≤ n, OnlyTables (lin i) (lout i) (din i) (dout i)) (htab : ∀ i < n, gPowBlocks (din (i + 1)) = gPowBlocks (dout i))
    (hown : ∀ i < n, (lin (i + 1)).Perm (lout i)) : (lin 0).length ≤ (lout n).length ∧ (lout n).length ≤ (lin 0).length + 2 := by
  obtain ⟨new, h1, -, -, h2⟩ := OnlyTables.calls (own := fun _ ↦ lin 0) (.refl _) n hcall htab fun i hi _ _ h ↦ (hown i hi).trans h
  have := h1.length_eq
  rw [List.length_append] at this
  omega

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off : Nat} {R M X : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ : RtState} {m : MachineData}

/-- **At a return before `cpu::prove`'s call**, no block is live but the entry's and `TABLES`' buffers. -/
theorem ReturnKept.tables (h : ReturnKept b tb cell off R M X t σ m) (hla : LiveApart b.σ₀ b.m0.dmem) (hT : GPowTablesAt b.σ₀ b.m0.dmem) :
    OnlyTables b.σ₀.live σ.live b.m0.dmem m.dmem :=
  .of (liveApart_nodup hla) (liveApart_nodup h.live) h.blocks h.named.1 h.named.2
    (fun _ hc ↦ ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live hT hc) fun _ hc ↦ ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live h.ready.tables hc

end

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.OnlyTables.calls
#guard_axioms ProverAsm.Contract.Prove.OnlyTables.calls_length
#guard_axioms ProverAsm.Contract.Prove.ReturnKept.tables
