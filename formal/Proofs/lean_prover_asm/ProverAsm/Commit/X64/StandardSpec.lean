module

public import ProverAsm.Commit.X64.StandardTablesLoop
public import ProverAsm.Commit.X64.StandardFrob

/-!
# `standard`'s contract, from its parts

`standard_run`: from the entry, the run reaches `standard`'s return with `StandardPost`, or the stop of a failed
allocation; the steps
`entry_ok`, `fill_ok`, `alloc2_ok`, `copy_ok`, `rows_ok`, `scale_ok`, `alloc3_ok`, the tables' loop
(`tables_loop`), `epilogue_ok`. `standard_spec`: `StandardSpec` from it.

What is taken as hypotheses: the callees' contracts (`malloc`, `memcpy`, `memset` and `F64::inv` with `Sc` bytes of
stack, `free` with the entry's). The entry's facts (`EntryFacts`) come from `StandardPre` (`entryFacts_of_pre`),
`FROBENIUS`'s words from its bytes (`frobeniusAt_of_bytes`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Contract.Commit.Room
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverX64V3Clmul.Field.Inv

@[expose] public section

section
variable [Kraken.Labels]

/-- What the statement's next round adds to `StandardPre`: the direction flag clear and RSP `8` modulo `16` at the
entry, as the System V ABI has them, and `FROBENIUS` (`FrobEntry`). -/
def EntryFacts (σ : RtState) (S : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ FrobEntry σ S m

/-- **The entry's facts from `StandardPre`**: its direction flag and RSP's alignment, and `FROBENIUS` at its label,
off the stack, none of the runtime's and apart from the result (`StandardPre.frob`), its words from its bytes
(`frobeniusAt_of_bytes`). -/
theorem entryFacts_of_pre {rt : Runtime} {S : Nat} {σ : RtState} {dim : Nat} {m : MachineData}
    (h : StandardPre rt S σ dim m) : EntryFacts σ S m := by
  obtain ⟨hb, hbuf, hown, hap⟩ := ProverAsm.Contract.Commit.Standard.StandardPre.frob h
  exact ⟨h.1, h.2.1, frobeniusAt_of_bytes hb, hbuf, hown, hap⟩

variable [Host]

/-- **The tables' loop**, from the tables' block (`AtB49`) to the return's block (`AtB127`). -/
def TablesLoop (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) : Prop :=
  ∀ σ B P T st, AtB49 k rt S σ0 dim m0 σ B P T st →
    Eventually (step1 Host.exe) (fun s => ∃ σ', AtB127 k rt S σ0 dim m0 σ' B P T s) st

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}

/-- **The tables' loop**: row after row from `b49` to the return's block. -/
theorem tables_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec rt Sc) (hmc : MemcpySpec rt Sc) : TablesLoop k rt S σ0 dim m0 := fun σ B P T _ h =>
  (b49_ok hp c h).bind fun _ hR => Sym.loop (fun n s => ∃ i, n = dim - i ∧ RH k rt S σ0 dim m0 σ B P T i s)
    (fun _ _ ⟨i, hn, hI⟩ => (row_ok hp c hSc hms hmc hI).mono fun _ h' => h'.elim
      (fun hR' => .inr ⟨_, by have := hI.lt; omega, i + 1, rfl, hR'⟩) fun h127 => .inl ⟨σ, h127⟩)
    ⟨0, rfl, hR⟩

/-- **The room that `standard(dim)` takes**: the basis, the rows and the tables. -/
@[expose] def stdRoom (dim : Nat) : Nat := blockRoom (8 * dim) + (blockRoom (8 * nOf dim) + blockRoom (6144 * dim))

/-- **`standard`'s run** from its entry: its return with `StandardPost`, or the stop of a failed allocation if `F`
holds. The three allocations take the runtime from `rt1` to `rt4`. -/
theorem standard_run {rt1 rt2 rt3 rt4 : Runtime} {F : Prop} (w1 : Weaker rt1 rt2) (w2 : Weaker rt2 rt3)
    (w3 : Weaker rt3 rt4) (hp : Placed code k) (c : Env0 rt1 S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hSi : invStack ≤ Sc) (hm1 : MallocTo rt1 rt2 F Sc (8 * dim)) (hm2 : MallocTo rt2 rt3 F Sc (8 * nOf dim))
    (hm3 : MallocTo rt3 rt4 F Sc (6144 * dim)) (hmc : MemcpySpec rt4 Sc) (hms : MemsetSpec rt4 Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt4 S) (hf : FrobEntry σ0 S m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      StandardPost rt4 S σ0 dim m0 st.data ∧ StandardCaps dim m0 st.data) ∨ (AtStop st ∧ F ∧ AllocStop st))
      ⟨m0, Kraken.label! standardLabel⟩ := by
  have c2 := c.weak w1
  have c3 := c2.weak w2
  have c4 := c3.weak w3
  have stop : ∀ {s}, AtStop s ∧ F ∧ AllocStop s → Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ StandardPost rt4 S σ0 dim m0 st.data ∧ StandardCaps dim m0 st.data) ∨
        (AtStop st ∧ F ∧ AllocStop st)) s :=
    fun h => .done _ (.inr h)
  refine entry_ok hp w1 c hm1 hSc fun st σ h1 => (fill_ok hp c2 h1).bind fun s hs => hs.elim (fun h18 => ?_) stop
  refine (alloc2_ok w2 hp c2 hm2 hSc h18).bind fun s ⟨σ', h2⟩ => (copy_ok hp c3 (MemcpySpec.weak w3 hmc) hSc h2).bind fun s hs =>
    hs.elim (fun ⟨P, h26⟩ => ?_) stop
  refine (rows_ok hp c3 h26).bind fun s h41 => (scale_ok hp c3 hinv hf (by omega) h41).bind fun s h47 =>
    (alloc3_ok w3 hp c3 hm3 hSc h47).bind fun s hs => hs.elim (fun ⟨σ'', T, h49⟩ => ?_) stop
  exact (tables_loop hp c4 hSc hms hmc _ _ _ _ _ h49).bind fun s ⟨_, h127⟩ =>
    (epilogue_ok hp c4 hfree h127).mono fun _ h => .inl h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`standard`'s contract with its exact stops**, from a heap with `stdRoom dim` bytes of room more than at its end.
-/
theorem standard_specAt (hp : Placed code k) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hSi : invStack ≤ Sc)
    {R : Nat → Runtime} {F : Prop} (hw : ∀ {a b}, a ≤ b → Weaker (R b) (R a))
    (hmal : ∀ n a, 0 < n → MallocTo (R (blockRoom n + a)) (R a) F Sc n) (a : Nat) (hmc : MemcpySpec (R a) Sc) (hms : MemsetSpec (R a) Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec (R a) S) (dim : Nat) :
    StandardSpecAt (R (stdRoom dim + a)) (R a) F S dim := by
  intro σ m hpre
  obtain ⟨hdf, hal, hf⟩ := entryFacts_of_pre hpre
  have hd := (StdPre.of_pre hpre).2.2.2.2.2.1
  have hn := nOf_ge dim (Nat.lt_succ_of_le (StdPre.of_pre hpre).2.2.2.2.2.2) hd
  have h1 := hmal (8 * dim) (blockRoom (8 * nOf dim) + (blockRoom (6144 * dim) + a)) (by omega)
  rw [show blockRoom (8 * dim) + (blockRoom (8 * nOf dim) + (blockRoom (6144 * dim) + a)) = stdRoom dim + a by
    unfold stdRoom; omega] at h1
  exact standard_run (hw (by unfold stdRoom; omega)) (hw (Nat.le_add_left _ _)) (hw (Nat.le_add_left _ _)) hp
    ⟨StdPre.of_pre hpre, hdf, hal, by omega⟩ hSc hSi h1 (hmal _ _ (by omega)) (hmal _ _ (by omega))
      hmc hms hinv hfree hf

/-- **`standard`'s contract with the capacities**, from the callees' contracts. -/
theorem standard_specT (hp : Placed code k) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hSi : invStack ≤ Sc)
    (hmal : MallocSpec rt Sc) (hmc : MemcpySpec rt Sc) (hms : MemsetSpec rt Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt S) (dim : Nat) :
    StandardSpecAt rt rt True S dim :=
  standard_specAt (R := fun _ => rt) hp hSc hSi (fun _ => Weaker.rfl) (fun _ _ h => mallocTo_of hmal h) 0 hmc hms hinv
    hfree dim

theorem standard_specC (hp : Placed code k) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hSi : invStack ≤ Sc)
    (hmal : MallocSpec rt Sc) (hmc : MemcpySpec rt Sc) (hms : MemsetSpec rt Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt S) : StandardSpecC rt S :=
  StandardSpecAt.spec (standard_specT hp hSc hSi hmal hmc hms hinv hfree)

/-- **`standard`'s contract**, from the callees' contracts. -/
theorem standard_spec (hp : Placed code k) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hSi : invStack ≤ Sc)
    (hmal : MallocSpec rt Sc) (hmc : MemcpySpec rt Sc) (hms : MemsetSpec rt Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt S) : StandardSpec rt S :=
  (standard_specC hp hSc hSi hmal hmc hms hinv hfree).spec

end

end

end ProverAsm.Commit.X64.Standard
