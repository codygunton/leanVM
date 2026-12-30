module

public import ProverAsm.Whir.X64.PcsOpen.Steps
public import ProverAsm.Whir.X64.PcsOpen.Edges
public import ProverAsm.Contract.Whir.PcsOpen.Config

/-!
# `pcs::open`: from the entry to the first `malloc`

The code checks the stack's length and `(μ, ρ)`, and reads the entry of `WHIR_QUERIES`. The two assertions and the
error path of `derive_config` are dead under `PcsOpenPre` (`mask_ok`, `len_ok`, `rho_ok`, `mu_lo`, `mu_hi`). The entry
of the table is not one of the code's own regions (`mineRs`), so the two cuts up to 45 have no outer memory; `c45_at`
is the cut with the body's.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (word_of_usizeAt usizeAt_of_wordAt bytes_of_usizeAt slot_apart)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-! ## The tests -/

/-- The mask of a lane's bits, as the code computes it from `μ`. -/
def laneMask (x : BitVec 64) : BitVec 64 :=
  UnOp.not.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 18446744073709551615)
    (UnOp.trunc.apply .W32 (BinOp.add.apply .W64 x (BitVec.ofNat 64 58))))

theorem laneMask_eq : ∀ i : Fin 15, laneMask (BitVec.ofNat 64 (16 + i.val)) = BitVec.ofNat 64 (2 ^ (10 + i.val) -
    1) := by
  decide +kernel

theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x

/-- The stack is whole lanes. -/
theorem mask_ok {μ n : Nat} (h1 : 16 ≤ μ) (h2 : μ ≤ 30) (hn : 2 ^ (μ - 6) ∣ n) (h64 : n < 2 ^ 64) :
    BinOp.and.apply .W64 (laneMask (BitVec.ofNat 64 μ)) (BitVec.ofNat 64 n) = 0 := by
  have e := laneMask_eq ⟨μ - 16, by omega⟩
  simp only [show 16 + (μ - 16) = μ by omega, show 10 + (μ - 16) = μ - 6 by omega] at e
  rw [e]
  show ext .W64 (low .W64 _ &&& low .W64 _) = 0
  rw [ext64, low64, low64]
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ (μ - 6) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt (show 2 ^ (μ - 6) - 1 < 2 ^ 64 by omega),
    Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_zero_of_dvd hn]
  rfl

theorem shl_one : ∀ i : Fin 15, BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (16 + i.val)) =
    BitVec.ofNat 64 (2 ^ (16 + i.val)) := by decide +kernel

/-- The stack is at most `2^μ` words. -/
theorem len_ok {μ n : Nat} (h1 : 16 ≤ μ) (h2 : μ ≤ 30) (hn : n ≤ 2 ^ μ) :
    (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 μ)) &&
      !CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 μ))) =
      false := by
  have e := shl_one ⟨μ - 16, by omega⟩
  simp only [show 16 + (μ - 16) = μ by omega] at e
  have hp : 2 ^ μ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [e]
  unfold CmpOp.apply
  simp only [low64]
  rcases Nat.lt_or_eq_of_le hn with h | h
  · have : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (2 ^ μ)) = true := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp]
      exact decide_eq_true h
    rw [this]
    rfl
  · rw [h, beq_self_eq_true, Bool.not_true, Bool.and_false]

theorem rho_ok : ∀ j : Fin 4,
    (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (1 + j.val)) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 3) &&
      !CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (1 + j.val)) (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 3)) = false := by decide +kernel

theorem mu_lo : ∀ i : Fin 15, CmpOp.ult.apply .W64 (BitVec.ofNat 64 (16 + i.val)) (BitVec.ofNat 64 16) = false := by
  decide +kernel

theorem mu_hi : ∀ i : Fin 15,
    (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (16 + i.val)) (BitVec.ofNat 64 18446744073709551600))
        (BitVec.ofNat 64 14) &&
      !CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (16 + i.val)) (BitVec.ofNat 64 18446744073709551600))
        (BitVec.ofNat 64 14)) = false := by decide +kernel

/-- The entry of the table, as the code computes its offset. -/
theorem slot_off : ∀ i : Fin 15, ∀ j : Fin 4,
    BitVec.ofNat 64 18446744073709551376 + BinOp.mul.apply .W64 (BitVec.ofNat 64 (1 + j.val)) (BitVec.ofNat 64 240) +
      BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (16 + i.val)) (BitVec.ofNat 64 18446744073709551600))
        (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * slotIdx (16 + i.val) (1 + j.val)) := by decide +kernel

/-- A `usize` the environment loads is its value. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (h : UsizeAt env.mem0 (off b o) n) : env.load r o 8 = BitVec.ofNat 64 n := by
  rw [← word_of_usizeAt h]
  refine (ProverAsm.Commit.X64.word_of_bytes fun t ht => ?_).symm
  rw [byteOf_load ht le_rfl, hb, BitVec.ofNat_add, ← BitVec.add_assoc, h.2 t (by
      rw [NativeRustc.length_wordBytes]; exact ht)]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 336 (gotLabs gotSyms)

theorem fixed_g0 : Fixed m0 336 (g0 m0) :=
  ⟨fun r => (entryG_low (by cases r <;> decide)).trans (fixedG_reg m0 336 r), entryG_low (by decide), by
    show entryG m0 336 _ 17 + _ = _
    rw [entryG_low (by decide)]
    exact BitVec.sub_add_cancel _ _⟩

/-- The entry's regions. -/
theorem entry_regions (hE : Entry rt S σ0 a m0) {d : MachineData} : (entry.envAt k (g0 m0) d).regions =
    [(rspOf m0 - BitVec.ofNat 64 336, 344), (a.committed, committedBytes), (a.stackVec, 24), (gotAddr "malloc", 8),
      (gotAddr "memcpy", 8), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 344), (g0 m0 4, 240), (g0 m0 3, 24), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8)] = _
  rw [base17 fixed_g0, show g0 m0 4 = reg m0 .rsi from fixed_g0.regs .rsi, hE.rsi,
    show g0 m0 3 = reg m0 .rdx from fixed_g0.regs .rdx, hE.rdx]
  rfl

/-- A byte of the frame is on the entry's stack. -/
theorem frame_scr (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {i : Nat} (hi : i < 344) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofNat 64 i) := by
  have := stk hE
  rw [scr_iff hE, toNat_add_ofNat _ _ (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS]
  omega

/-- A range off the stack is apart from the frame. -/
theorem frame_apart (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {b : BitVec 64} {n : Nat} (h : OffStack m0 S b n) :
    Apart (rspOf m0 - BitVec.ofNat 64 336) 344 b n := by
  have h1 := stk hE
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [rsp_sub hE le_rfl] at h2
  rw [rsp_sub hE hS]
  omega

omit [Host] in
theorem flip {b b' : BitVec 64} {n n' : Nat} (h : Apart b n b' n') : Apart b' n' b n := by
  unfold Apart at *
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have hst := stk hE
  have hgot := hE.rtPre.2.2.2.2.1
  have hoff := hE.rtPre.2.2.2.2.2
  have hreads : ∀ r ∈ [(a.committed, committedBytes), (a.stackVec, 24)], r ∈ a.regions := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold PcsOpenArgs.regions
    rcases hr with rfl | rfl <;> simp
  have hread : ∀ r ∈ [(a.committed, committedBytes), (a.stackVec, 24)], OffStack m0 S r.1 r.2 ∧ GotApart r.1 r.2 :=
    fun r hr => by
      have := hE.regs.1 r (by simp [hreads r hr])
      exact ⟨this.1, this.2.2⟩
  have hgf : ∀ l ∈ runtimeSyms, Apart (rspOf m0 - BitVec.ofNat 64 336) 344 (gotAddr l) 8 := fun l hl =>
    ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide)
      (fun i hi => frame_scr hE hS hi) fun i hi => hoff l hl i hi
  have hC := hread (a.committed, committedBytes) (by simp)
  have hV := hread (a.stackVec, 24) (by simp)
  have hCg : ∀ l ∈ runtimeSyms, Apart a.committed committedBytes (gotAddr l) 8 := fun l hl =>
    flip (slot_apart hC.1.1 (show 0 < committedBytes by decide) (hC.2 l hl))
  have hVg : ∀ l ∈ runtimeSyms, Apart a.stackVec 24 (gotAddr l) 8 := fun l hl =>
    flip (slot_apart hV.1.1 (show 0 < 24 by decide) (hV.2 l hl))
  have hgg : ∀ l ∈ runtimeSyms, ∀ l' ∈ runtimeSyms, l ≠ l' → Apart (gotAddr l) 8 (gotAddr l') 8 := fun l hl l' hl'
      hne =>
    pairwise_of_mem (fun _ _ h => flip h) hgot.2.2 hl hl' hne
  have hcs : Apart a.committed committedBytes a.stackVec 24 := by
    have h2 := hE.regs.2
    rw [List.append_assoc, List.append_assoc, List.pairwise_append] at h2
    unfold PcsOpenArgs.regions at h2
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp h2.1).1).2).1 (a.stackVec, 24) (by
        simp)
  refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_
  · rw [entry_regions hE] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · show _ + 344 ≤ 2 ^ 64; rw [rsp_sub hE hS]; omega
    · exact hC.1.1
    · exact hV.1.1
    · exact (hgot.1 _ (by decide)).2.1
    · exact (hgot.1 _ (by decide)).2.1
    · exact (hgot.1 _ (by decide)).2.1
  · rw [entry_regions hE] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · intro i hi
      have := hE.rtPre.1.2.2 (S - 336 + i) (by simp only at hi; omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 336 + i) =
        rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
          simp only at hi
          rw [toNat_add_ofNat _ _ (by rw [rsp_sub hE le_rfl]; omega), rsp_sub hE le_rfl,
            toNat_add_ofNat _ _ (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS]
          omega)] at this
    · exact read_mapped hE (by simp)
    · exact read_mapped hE (by simp)
    · exact (hgot.1 _ (by decide)).1.1
    · exact (hgot.1 _ (by decide)).1.1
    · exact (hgot.1 _ (by decide)).1.1
  · rw [entry_regions hE]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨frame_apart hE hS hC.1, frame_apart hE hS hV.1, hgf _ (by decide), hgf _ (by decide), hgf _ (by decide)⟩,
      ⟨hcs, hCg _ (by decide), hCg _ (by decide), hCg _ (by decide)⟩, ⟨hVg _ (by decide), hVg _ (by decide), hVg _ (by
          decide)⟩,
      ⟨hgg _ (by decide) _ (by decide) (by decide), hgg _ (by decide) _ (by decide) (by decide)⟩,
      hgg _ (by decide) _ (by decide) (by decide)⟩

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- **At the entry.** -/
theorem entry_at (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) :
    At2 k m0 336 NoOut NoH entry (fun _ d => d = m0) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.entry2 (entry_wf hE hS) ?_ (fun _ _ _ _ _ _ h => h) rfl
  refine entryGot_words (rest := [(4, 240), (3, 24)]) (ret := 0) fun l hl i hi => ?_
  have hw := (hE.rtPre.2.2.2.2.1.1 l (by revert l; decide)).1
  have := bytes_of_usizeAt (usizeAt_of_wordAt hw (BitVec.isLt _)) i hi
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

end

end

end ProverAsm.Whir.X64.PcsOpen
