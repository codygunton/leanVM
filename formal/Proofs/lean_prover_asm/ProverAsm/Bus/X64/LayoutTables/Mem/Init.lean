module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Pre
public import ProverAsm.Bus.X64.LayoutTables.Mem.W1

/-!
# `Flushes::memory`: `constant(SEP_MEM)` and `col(count, 1)`

From the entry: `malloc(544)` (`entry_step`), its null test (`m1_step`), the leaf that builds `constant(SEP_MEM)`
at the frame's 32, a record, and copies the address to the frame's 56, its words the ghosts 22 to 24 (`b1_step`,
`AddrG`), and `col(count, 1)` into the frame's 128, a record (`x1_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_short)
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- The address's words, the ghosts 22 to 24. -/
def AddrG (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 22 = word m0.dmem (off (reg m0 .rsi) 0) ∧ g 23 = word m0.dmem (off (reg m0 .rsi) 8) ∧
    g 24 = word m0.dmem (off (reg m0 .rsi) 16)

/-- The records at `x1`: `constant(SEP_MEM)` at the frame's 32. -/
abbrev rX1 : GRecs := { r0 with fs := [(32, constant eGen)] }

/-- The records at `c1`: and `col(count, 1)` at the frame's 128. -/
abbrev rC1 (m0 : MachineData) : GRecs := { r0 with fs := [(32, constant eGen)] ++ [(128, col (reg m0 .rdx).toNat 1)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **A word of the address, loaded at a cut** whose dirty ranges are the frame's or born regions': as at the
entry. -/
theorem addr_load (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c P g st) (hc : Std c = true) (hd : DirtyOk 208 c = true) {o : Nat} (ho : o + 8 ≤ 24) :
    (c.envAt k g st.data).load 1 o 8 = word m0.dmem (off (reg m0 .rsi) o) := by
  have hb : (c.envAt k g st.data).regions[1]? = some (reg m0 .rsi, 24) := by
    show (c.regions g)[1]? = _
    rw [region_get hc (by decide)]
    show some (g Reg64.rsi.idx, 24) = _
    rw [hA.fixed.regs .rsi]
  have hmem : (reg m0 .rsi, 24) ∈ regs0 m0 := List.mem_cons_self ..
  have hmine : ∀ i < 8, Mine [] σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (o + i)) := fun i hi =>
    regs0_mine h hC hmem (i := o + i) (by simp only; omega)
  refine load_of_bytes fun i hi => ?_
  rw [Env.base_eq hb, BitVec.add_assoc, ← BitVec.ofNat_add]
  show st.data.dmem.get? _ = _
  rw [mine_kept hC hA hd (hmine i hi), ← get?_of_word (fun j hj => ?_) hi, off, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hmine j hj).1

/-- **`.LCPI1187_0` 32-byte aligned** (`lcpiAligned`) at a cut `c'` with the ghosts of a cut `c`, both `Std`. -/
theorem lcpi_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {c c' : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c P g st) (hc : Std c = true) (hc' : Std c' = true) {d : MachineData} :
    ∀ q ∈ lcpiAligned, (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [lcpiAligned, List.mem_singleton] at hq
  subst hq
  have h19 := base_lab hA hc (j := 1) (by decide)
  have hal := (tab_ok h (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 3 = g 19 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[3]? = _
    rw [region_get hc' (by decide)]
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h19, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-- **`malloc(544)`**, from the entry to `m1`: the constant's leaf null or a new block. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtM k S σ0 m0 m1 (HMal rt σ0 m0 208 (fun _ => True) r0 [] 50 544) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h (by omega)
  have hA : AtM k S σ0 m0 entry (Held rt σ0 m0 208 (fun _ => True) r0 []) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
    (entry_at h hC).reP (held_entry h _)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := entry_regs
  exact a_mal (padF := fun _ => []) (A := entry) (B := m1) (σs := []) (j := 50) hmal hSr h (by decide) (p := 6)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc entry_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => trivial)

/-- **The constant's leaf**, from `m1` to `b1`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem m1_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 m1 (HMal rt σ0 m0 208 (fun _ => True) r0 [] 50 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtM k S σ0 m0 b1 (Held rt σ0 m0 208 (fun _ => True) r0 [(g' 50, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := m1) (B := b1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz (blkIn_short (by decide) (by decide)) hm hpc m1_edge m1_within
    (by decide) (lcpi_ok h hA (by decide) (by decide))

/-- **`constant(SEP_MEM)` and the address copied**, from `b1` to `x1`: the constant a record at the frame's 32, the
address's words the ghosts 22 to 24. -/
theorem b1_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 b1 (Held rt σ0 m0 208 (fun _ => True) r0 [(g 50, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtM k S σ0 m0 x1 (Held rt σ0 m0 208 (AddrG m0) rX1 []) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB1 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨gOf addrLoads (b1.envAt k g st.data), ?_⟩, trivial⟩
  have hld : ∀ o, o + 8 ≤ 24 → (b1.envAt k g st.data).load 1 o 8 = word m0.dmem (off (reg m0 .rsi) o) :=
    fun o ho => addr_load h hC hA (by decide) (by decide +kernel) ho
  exact a_const (A := b1) (B := x1) (pad0 := []) h hS (by decide) (p := 6) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(50, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc (σs := addrLoads)
    b1_edge b1_within (by decide) (by decide +kernel) (by decide) (by decide) (o := 32) (rl := 6) (by omega) rfl
    eGen (2, 0, 0) (by decide) (by decide) (by decide) b1_const b1_len (by simp)
    (fun _ => ⟨hld 0 (by omega), hld 8 (by omega), hld 16 (by omega)⟩)

/-- **`col(count, 1)`**, from `x1` to `c1`: a record at the frame's 128, of height `0`. -/
theorem x1_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 x1 (Held rt σ0 m0 208 (AddrG m0) rX1 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtM k S σ0 m0 c1 (Held rt σ0 m0 208 (AddrG m0) (rC1 m0) []) g' st') st := by
  have hC := ctx h (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := x1_regs
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hw := callOk2_within x1_call
  have hF := Held.leaf hC hA hA.p hstd (blkIn_short (by decide) (by decide)) hm hw (by decide) x1_writes (by decide)
  have hkm := keptMine_leaf hC hA (by decide) hm hw (by decide)
  have hrsi : (reg st1.data .rsi).toNat = (reg m0 .rdx).toNat := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 3).toNat = _
    exact congrArg BitVec.toNat (hA.fixed.regs .rdx)
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (held_new (l := colLabel) (B := c1) (σs := []) (res := []) (padF := fun _ => [])
    (r := rX1) (r' := rC1 m0)
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hC hSr (p := 6) (by decide) rfl hA hstd
    hm hpc hF (fun _ _ => blkIn_short (by decide) (by decide)) (o := 128) (by omega) x1_call (by decide +kernel) hr1 hr2
    (by decide) (by decide) (fun _ q hq => by cases hq) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf hrdi => colPreM h hC hSr hrsp hk0 hrt hkm hdf (by omega) (by omega) hrdi
      hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, hh0, hNB, hno, hdf2⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, fun hat => ?_⟩)
    (Q := AddrG m0) fun _ => hF.2.1) fun _ h => h
  have hrdi : reg st1.data .rdi = frB 208 m0 + BitVec.ofNat 64 128 := (hm.regs .rdi _ hr2).trans (hstd.ptr 128)
  rw [hrsi, hrdx, hrdi] at hform
  rw [hrdi] at hh0
  obtain ⟨h1, h2⟩ := hat.push (o := 128) (by rw [off]; exact hform) (fun _ i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, hh0, le_refl _⟩)
  exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Mem
