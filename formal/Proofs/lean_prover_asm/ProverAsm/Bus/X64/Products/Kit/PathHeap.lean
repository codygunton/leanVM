module

public import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.RustHeap
import ProverAsm.Heavy

/-!
# `malloc` and `realloc` from a stretch
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {s0 st : MachineState} {R : MachineState → Prop} {n : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t

/-- **`malloc(n)`**: a refusal, or a block more. -/
theorem Path.malloc (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live)
    (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! "malloc") (hdi : (reg st.data .rdi).toNat = n) (hn : 0 < n) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' l2', (reg st'.data .rax = 0 ∧ l2' = l2 ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ MallocAligned n (reg st'.data .rax) ∧ l2' = (reg st'.data .rax, n) :: l2) → Path' L hold h0 lines (depth m0) l1 l2' σ'' pv sp bytes st'.data →
      After m0 rw s0 st "malloc" [] (l1 ++ pv.block 1 ++ l2) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine malloc_step H hmal hSr P.kept hpc hdi hn hs fun st' σ'' own' hc hk ha ↦ ?_
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
  · exact cont st' σ'' l2 (.inl ⟨hx, rfl, why⟩) (P.after hk ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin b hb, pin b hb⟩)) ha
  · refine cont st' σ'' _ (.inr ⟨hx, hal, rfl⟩) (P.after (hk.perm List.perm_middle) ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) (fun b hb ↦ ?_)
      (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨List.mem_cons_of_mem _ (pin b hb), pin b hb⟩)) ha
    exact (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **`realloc` or `__rust_realloc`** of the block `c` to `n` bytes, by the name `l`: a refusal, or a block in its place that has its first bytes. -/
theorem Path.regrow (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live)
    {c : BitVec 64 × Nat} (hc : c ∉ hold) (P : Path' L hold h0 lines (depth m0 + 8) l1 (c :: l2) σ' pv sp bytes st.data) {l : Label} (hpc : st.pc = Kraken.label! l) (hdi : reg st.data .rdi = c.1)
    (hl : l = "realloc" ∧ (reg st.data .rsi).toNat = n ∨ l = rustReallocLabel ∧ (reg st.data .rsi).toNat = c.2 ∧ (reg st.data .rdx).toNat = 8 ∧ (reg st.data .rcx).toNat = n) (hn : 8 ≤ n) (hs : Reaches s0 st)
    (null : ∀ st' σ'', reg st'.data .rax = 0 → Host.refuses → Path' L hold h0 lines (depth m0) l1 (c :: l2) σ'' pv sp bytes st'.data → After m0 rw s0 st l [] (l1 ++ pv.block 1 ++ (c :: l2)) st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 → BytesAt st'.data.dmem (reg st'.data .rax) (NativeRustcX64.bytesOf st.data.dmem c.1 (min c.2 n)) →
      Path' L hold h0 lines (depth m0) l1 ((reg st'.data .rax, n) :: l2) σ'' pv sp bytes st'.data → After m0 rw s0 st l [] ((l1 ++ pv.block 1 ++ (c :: l2)).filter (· ∉ [c])) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hperm : (l1 ++ pv.block 1 ++ (c :: l2)).Perm (c :: (l1 ++ pv.block 1 ++ l2)) := List.perm_middle
  have hnd := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup P.kept))
  have hmem : c ∈ l1 ++ pv.block 1 ++ (c :: l2) := hperm.mem_iff.mpr List.mem_cons_self
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hsub : ∀ x ∈ l1 ++ pv.block 1 ++ l2, x ∈ (l1 ++ pv.block 1 ++ (c :: l2)).filter (· ∉ [c]) := fun x hx ↦
    List.mem_filter.mpr ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx), decide_eq_true fun hx' ↦ hnd.1 (List.mem_singleton.mp hx' ▸ hx)⟩
  have sub2 : ∀ b ∈ hold, b ∈ l1 ++ l2 := fun b hb ↦ (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ (List.mem_cons.mp h).elim (fun e ↦ absurd (e ▸ hb) hc) (List.mem_append_right _)
  have N : ∀ st' σ'', reg st'.data .rax = 0 → Host.refuses → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines (l1 ++ pv.block 1 ++ (c :: l2)) st'.data → After m0 rw s0 st l [] (l1 ++ pv.block 1 ++ (c :: l2)) st' → Eventually (step1 Host.exe) R st' :=
    fun st' σ'' hx why hk ha ↦ null st' σ'' hx why (P.after hk ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦
      have := List.mem_append_left (c :: l2) (List.mem_append_right l1 hb); ⟨this, this⟩)) ha
  have C : ∀ st' σ'', reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 → BytesAt st'.data.dmem (reg st'.data .rax) (NativeRustcX64.bytesOf st.data.dmem c.1 (min c.2 n)) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines ((reg st'.data .rax, n) :: (l1 ++ pv.block 1 ++ (c :: l2)).filter (· ∉ [c])) st'.data →
      After m0 rw s0 st l [] ((l1 ++ pv.block 1 ++ (c :: l2)).filter (· ∉ [c])) st' → Eventually (step1 Host.exe) R st' := fun st' σ'' hx hal hb hk ha ↦ by
    have hnd2 := List.nodup_cons.mp (own_nodup hk)
    have k2 : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines (l1 ++ pv.block 1 ++ ((reg st'.data .rax, n) :: l2)) st'.data :=
      hk.sub (fun b hb ↦ (List.mem_cons.mp (List.perm_middle.subset hb)).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (hsub b h))
        (List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h ↦ hnd2.1 (hsub _ h), hnd.2⟩))
    refine cont st' σ'' hx hal hb (P.after k2 ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ hsub b ?_) (fun b hb ↦ ?_) (tr_after H hps hop P.tr k2 ha fun b hb ↦ ⟨List.mem_append_left _ (List.mem_append_right _ hb), hsub b (pin b hb)⟩)) ha
    · exact (List.mem_append.mp (sub2 b hb)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    · exact (List.mem_append.mp (sub2 b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)
  rcases hl with ⟨rfl, hsi⟩ | ⟨rfl, hsi, hdx, hcx⟩
  · exact realloc_step H hre hSr P.kept hmem hpc hdi hsi (by omega) hs N fun st' σ'' hx hal ↦ C st' σ'' hx (hal 3 (by decide) hn)
  · exact rust_realloc_step H hre' hSr P.kept hmem hpc hdi hsi hdx hcx (by omega) hs N C

end

#guard_axioms Path.malloc
#guard_axioms Path.regrow

end ProverAsm.Bus.X64.Products.Kit
