module

public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Commit.X64.NotWritten
public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Heavy

/-!
# The bus's calls write none of their read-only regions

`ProductsPre`, `TablePre` and `BalancePre` let two read-only regions share bytes (`RegionsRo`). Sharing is harmless
because no code writes any of them during the call. `CallWrites` is all that the call may write, at any time: the
stack, the runtime's memory, what was unmapped (the workers' stacks and new blocks among it), the pool's memory and the
workers' scratches (`DispatchMem`, so the nested dispatches' workers too), the arguments' writable regions and
`IN_TASK`'s byte.

- `products_ro_not_written`, `table_ro_not_written`, `balance_ro_not_written`: no byte of a read-only region is one.
- `ro_unchanged`: so in any memory that differs from the entry's in `CallWrites` alone, at the return or at any state
  before it, these regions hold the entry's bytes.
- `products_ro_kept`, `table_ro_kept`, `balance_ro_kept`: at the return.
-/

namespace ProverAsm.Contract.Bus

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {m m' : MachineData}

/-- **All that a call may write** while it runs, `rw` its writable regions. -/
def CallWrites (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (rw : List (BitVec 64 × Nat))
    (m : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ pool wp T sc m p ∨ InRegions rw p

omit [Kraken.Labels] in
/-- Regions that do not wrap around and are apart share no byte. -/
theorem regionsApart_of_apart {A B : List (BitVec 64 × Nat)} (hA : ∀ r ∈ A, NoWrap r.1 r.2)
    (hB : ∀ r ∈ B, NoWrap r.1 r.2) (h : ∀ a ∈ A, ∀ b ∈ B, Apart a.1 a.2 b.1 b.2) : RegionsApart A B := by
  rintro p ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩
  have h1 := h a ha b hb
  unfold Apart at h1
  rw [NativeRustcX64.Sym.inRange_iff (hA a ha)] at hpa
  rw [NativeRustcX64.Sym.inRange_iff (hB b hb)] at hpb
  omega

/-- **A read-only region holds no byte that the call writes.** -/
theorem ro_not_written {rw ro : List (BitVec 64 × Nat)} (hst : StackOk m S)
    (hsafe : RodataSafe σ pool wp T m.dmem ro) (hoff : ∀ t ∈ ro, OffStack m S t.1 t.2) (hrw : RegionsApart ro rw)
    (hsc : RegionsApart (sc.regions T) ro) (hlate : LateApart σ T sc.tbs ro) {p : BitVec 64} (hp : InRegions ro p) :
    ¬ CallWrites S σ pool wp T sc rw m p := by
  obtain ⟨t, ht, hin⟩ := id hp
  obtain ⟨i, hi, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
  have h1 := (hsafe t ht).1 i hi
  have h2 := (hsafe t ht).2 i hi
  rw [← e] at h1 h2
  exact not_or.mpr ⟨not_dispatchMem (Fragment.not_scratchRet_of_offStack hst (hoff t ht) hin) h1 h2.1
    (not_or.mpr ⟨h2.2, fun ⟨hT, hl⟩ ↦ hlate hT p hl hp⟩)
    fun h ↦ hsc p h hp, hrw p hp⟩

/-- **The read-only regions are unchanged** in any memory that differs from the entry's only in what the call may
write. -/
theorem ro_unchanged {rw ro : List (BitVec 64 × Nat)}
    (h : ∀ p, InRegions ro p → ¬ CallWrites S σ pool wp T sc rw m p) {d : DataMem}
    (hd : SameOutside m.dmem d (CallWrites S σ pool wp T sc rw m)) {p : BitVec 64} (hp : InRegions ro p) :
    d.get? p = m.dmem.get? p :=
  hd p (h p hp)

/-- **The read-only regions of `ProductsPre` and `TablePre`**, the tables `ts`, the `tls_index`, the round constants and
the jobs' vtables `vs`, from the clauses that both state. -/
theorem rodata_not_written {rw : List (BitVec 64 × Nat)} {ts : List (Label × List UInt8)} {vs : List (Label × Nat)}
    (hst : StackOk m S) (hrod : RodataPre S ts rw m)
    (hsafe : RodataSafe σ pool wp T m.dmem (tableRegions ts ++ (busShared ++ vtableRegions vs) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel]))
    (hreg : RegionsRo σ m S rw (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions vs))
    (hsc : ScratchPre T sc (rw ++ (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions vs) ++ tableRegions ts))
    (hlate : LateApart σ T sc.tbs (tableRegions ts ++ (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions vs))) :
    ∀ p, InRegions (tableRegions ts ++ (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions vs)) p →
      ¬ CallWrites S σ pool wp T sc rw m p := by
  have hap := regionsApart_of_apart (fun t ht ↦ (hreg.2.1 t ht).1.1) (fun r hr ↦ (hreg.1.1 r hr).1.1) hreg.2.2
  refine fun p hp ↦ ro_not_written hst (fun t ht ↦ hsafe t ?_) (fun t ht ↦ ?_) (fun q ⟨t, ht, hq⟩ ↦ ?_)
    (fun q hq ⟨t, ht, hq'⟩ ↦ hsc q hq ⟨t, ?_, hq'⟩) hlate hp
  · rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (List.mem_append_left _ ht)
    · rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_right _ ht
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rcases List.mem_cons.mp ht with rfl | ht
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_append_right _ ht
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (hrod.1 x hx).2.2
    · exact (hreg.2.1 t ht).1
  · rcases List.mem_append.mp ht with ht | ht
    · exact hrod.2 q ⟨t, ht, hq⟩
    · exact hap q ⟨t, ht, hq⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_right _ ht
    · exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- A return (`FreesPost`) changes memory only in what the call may write. -/
theorem same_of_frees {σ' : RtState} {W : BitVec 64 → Prop} {rw taken : List (BitVec 64 × Nat)}
    (h : FreesPost rt S σ σ' pool wp cell T sc W taken m m') (hW : ∀ p, W p → InRegions rw p) :
    SameOutside m.dmem m'.dmem (CallWrites S σ pool wp T sc rw m) := fun p hp ↦
  h.2.2.2 p fun hq ↦ hp (hq.imp id (hW p))

/-! ## `gkr::prove_products_with` -/

/-- `prove_products_with`'s writable regions. -/
abbrev productsRw (a : ProductsArgs) (sc : Scratches) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.regions m ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- `prove_products_with`'s read-only regions: its tables, the `tls_index`, the round constants, its jobs' vtables. -/
abbrev productsRo : List (BitVec 64 × Nat) :=
  tableRegions productsRodata ++ (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)))

/-- **No byte of `prove_products_with`'s read-only regions is written during the call.** -/
theorem products_ro_not_written {a : ProductsArgs} (h : ProductsPre rt S σ T pool wp cell sc a m) :
    ∀ p, InRegions productsRo p → ¬ CallWrites S σ pool wp T sc (productsRw a sc m) m p := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, hrod, -, -, hsafe, hreg, hsc, -, -, -, -, -, hlate⟩ := h
  exact rodata_not_written hrt.1 hrod hsafe hreg hsc hlate

/-- `prove_products_with`'s read-only regions hold the entry's bytes at the return. -/
theorem products_ro_kept {a : ProductsArgs} (h : ProductsPre rt S σ T pool wp cell sc a m)
    (hq : ProductsPost rt S σ T pool wp cell sc a m m') {p : BitVec 64} (hp : InRegions productsRo p) :
    m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨σ', -, -, -, -, -, -, -, -, hf, -⟩ := hq
  exact ro_unchanged (products_ro_not_written h) (same_of_frees hf fun _ ⟨r, hr, hx⟩ ↦
    ⟨r, List.mem_append_left _ hr, hx⟩) hp

/-! ## `table_sumcheck::prove` -/

/-- `table_sumcheck::prove`'s regions, those it writes among them. -/
abbrev tableRw (a : TableArgs) (sc : Scratches) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.regions m ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- `table_sumcheck::prove`'s read-only regions, as `productsRo`. -/
abbrev tableRo : List (BitVec 64 × Nat) :=
  tableRegions tableRodata ++ (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)))

/-- **No byte of `table_sumcheck::prove`'s read-only regions is written during the call.** -/
theorem table_ro_not_written {a : TableArgs} (h : TablePre rt S σ T pool wp cell sc a m) :
    ∀ p, InRegions tableRo p → ¬ CallWrites S σ pool wp T sc (tableRw a sc m) m p := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, -, -, hrod, -, -, hsafe, hreg, hsc, -, -, -, -, -, hlate⟩ := h
  exact rodata_not_written hrt.1 hrod hsafe hreg hsc hlate

/-- `table_sumcheck::prove`'s read-only regions hold the entry's bytes at the return. -/
theorem table_ro_kept {a : TableArgs} (h : TablePre rt S σ T pool wp cell sc a m)
    (hq : TablePost rt S σ T pool wp cell sc a m m') {p : BitVec 64} (hp : InRegions tableRo p) :
    m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨σ', -, -, -, -, -, -, -, -, hf, -⟩ := hq
  exact ro_unchanged (table_ro_not_written h) (same_of_frees hf fun _ ⟨r, hr, hx⟩ ↦
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)), hx⟩) hp

/-! ## `leaf::prove_balance` -/

/-- `prove_balance`'s writable regions: its stack arguments, the result and the transcript, their blocks, `IN_TASK`. -/
abbrev balanceRw (a : BalanceArgs) (sc : Scratches) (m : MachineData) : List (BitVec 64 × Nat) :=
  balanceArgs m ++ (reg m .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m 8)) ++ balanceBlocks m a ++
    [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- `prove_balance`'s read-only regions: its tables, `push_terms`' jump table, the round constants, the `tls_index`,
its jobs' vtables. -/
abbrev balanceRo : List (BitVec 64 × Nat) :=
  tableRegions balanceRodata ++ [jumpTableRegion pushTermsJT pushTermsArms] ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ balanceVts

/-- **No byte of `prove_balance`'s read-only regions is written during the call.** -/
theorem balance_ro_not_written {a : BalanceArgs} (h : BalancePre rt S σ T pool wp cell sc a m) :
    ∀ p, InRegions balanceRo p → ¬ CallWrites S σ pool wp T sc (balanceRw a sc m) m p := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -, ⟨hvr, hvs, hvc⟩, hlate⟩, hsc, -, -, hsafe, -⟩ := h
  intro p ⟨t, ht, hin⟩
  rcases List.mem_append.mp ht with ht | ht
  swap
  · exact ro_not_written hrt.1 hvs (fun t ht ↦ (hvr.2.1 t ht).1)
      (regionsApart_of_apart (fun t ht ↦ (hvr.2.1 t ht).1.1) (fun r hr ↦ (hvr.1.1 r hr).1.1) hvr.2.2) hvc
      (fun hT p hl ⟨t, ht, hq⟩ ↦ hlate hT p hl ⟨t, List.mem_append_right _ ht, hq⟩) ⟨t, ht, hin⟩
  have hp : InRegions (tableRegions balanceRodata ++ [jumpTableRegion pushTermsJT pushTermsArms] ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) p := ⟨t, ht, hin⟩
  refine ro_not_written hrt.1 (fun t ht ↦ hsafe t ?_) (fun t ht ↦ (hreg.2.1 t ht).1)
    (regionsApart_of_apart (fun t ht ↦ (hreg.2.1 t ht).1.1) (fun r hr ↦ (hreg.1.1 r hr).1.1) hreg.2.2)
    (fun q hq ⟨t, ht, hq'⟩ ↦ hsc q hq ⟨t, ?_, hq'⟩)
    (fun hT p hl ⟨t, ht, hq⟩ ↦ hlate hT p hl ⟨t, List.mem_append_left _ ht, hq⟩) hp
  · rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
        · exact List.mem_append_left _ (List.mem_append_right _ ht)
      · rw [List.mem_singleton.mp ht]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ ht
  · rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))
        · exact List.mem_append_left _ (List.mem_append_right _ ht)
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)

/-- **`prove_products_with`'s tables are apart from `IN_TASK`'s byte at `prove_balance`'s call** (`ProductsPre`'s
`RodataPre`): they are tables of `prove_balance`, which writes that byte. -/
theorem products_tables_off_inTask {a : BalanceArgs} (h : BalancePre rt S σ T pool wp cell sc a m) :
    RegionsApart (tableRegions productsRodata) [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] := by
  intro p ⟨r, hr, hp⟩ ⟨q, hq, hpq⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have hb : t ∈ balanceRodata := by
    unfold balanceRodata
    exact List.mem_append_right _ ht
  exact balance_ro_not_written h p
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨t, hb, rfl⟩)))), hp⟩ (.inr ⟨q, List.mem_append_right _ hq, hpq⟩)

/-- `prove_balance`'s read-only regions hold the entry's bytes at the return. -/
theorem balance_ro_kept {a : BalanceArgs} (h : BalancePre rt S σ T pool wp cell sc a m)
    (hq : BalancePost rt S σ T pool wp cell sc a m m') {p : BitVec 64} (hp : InRegions balanceRo p) :
    m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨σ', -, -, -, -, -, hf, -⟩ := hq
  exact ro_unchanged (balance_ro_not_written h) (same_of_frees hf fun _ ⟨r, hr, hx⟩ ↦
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), hx⟩) hp

end

#guard_axioms products_ro_kept
#guard_axioms table_ro_kept
#guard_axioms balance_ro_kept

end ProverAsm.Contract.Bus
