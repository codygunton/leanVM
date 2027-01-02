module

public import ProverX64V3Clmul.Runtime.OwnFrame
public meta import ProverX64V3Clmul.Runtime.OwnFrame
public import ProverX64V3Clmul.Runtime.ZeroedSiteStandard
public meta import ProverX64V3Clmul.Runtime.ZeroedSiteStandard
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Runtime.Mono

/-!
# The first site of the WHIR prover, from the function's entry (x86-64)

`whir_site_shift_via_standard` has premises on the frame at directive `4636`. Here they come from the function's entry, without a walk of the 4,600 directives between:

- `whirBody_flat`: no instruction of the function but the prologue's, the epilogue's and `ud2` writes RSP or returns (a check of the text, by the kernel);
- `whir_prologue`: the first 9 instructions set RSP `7816` lower and write only the frame;
- **`whir_frame_from_entry`**: at each place that the function's own run (`OwnRun`) comes to, RSP is `7816` below the entry's, the direction flag is clear, and the stack is mapped and not the runtime's. So `Frame` and the alignment at `4636` hold;
- `whir_to_standard_call`: the registers and the memory at the call of `standard` at `4654`;
- **`whir_site_shift_from_entry`**: the site. Its premises are the entry's (`WhirEntry`), `standard`'s contract, and that R10 is at least 2 at `4636` (the table's dimension is R10's logarithm, and `StandardPre` asks for at least 1).
- `whir_to_retained_call`, **`whir_retained_standard_cut`**: the other call of `standard`, at `2499`, `ligero_commit_ext`'s table that `LigeroWitness` keeps (the retained constructor). From `2496` with the dimension RAX + R14 between `1` and `63`, `standard` returns at `2500` with `StandardPost`, or the machine stops; `StandardPre` again from the entry.

**What the run itself says** (`WhirRun`): no own step writes the runtime's memory, its GOT slots or `standard`'s tables, and each callee returns with `CallOk`. These are facts of the execution. The function's proof has to give them, and nothing here does.
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Runtime.SpKeep

set_option Elab.async false

@[expose] public section

/-- The function's directives but the prologue (`0` to `9`), the epilogue (`8295` to `8302`) and `ud2` (`9499`). -/
def WhirBody (j : Nat) : Prop := ((10 ≤ j ∧ j < 10 + 8285) ∨ (8303 ≤ j ∧ j < 8303 + 1196)) ∨ (9500 ≤ j ∧ j < 9500 + 1573)

sym_walk wWhirPrologue := run code [] [10] 0 (init [7824] [(.rsp, .ptr 0 7816)])

-- `wToStandard`'s walk again: the states of a walk can be read only in its own module.
sym_walk wToCall := run code [] [] 4636 (siteSA 2880)

-- From directive `2496` to the call of `standard` at `2499`: `ligero_commit_ext`'s table, inlined.
sym_walk wToRetained := run code [] [] 2496 (siteS 2880)

/-- The stack of the function: the `S` bytes that `standard` takes, the function's frame, and the return address. `m` is the entry's state. -/
def whirStack (S : Nat) (m : MachineData) (q : BitVec 64) : Prop := scratchRet m (7824 + S) q

/-- The memory that `standard` reads and no code writes: the runtime's GOT slots, and the tables. -/
def whirRo [Kraken.Labels] (q : BitVec 64) : Prop :=
  (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) ∨ ∃ r ∈ tableRegions standardTables, ∃ i < r.2, q = r.1 + BitVec.ofNat 64 i

/-- **The function's entry**: the System V ABI's direction flag and RSP, the runtime's state with the stack of the function and of `standard`, and `standard`'s tables at their labels, off the stack and not the runtime's. Two tables may share bytes (`RegionsRo`). -/
structure WhirEntry [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rt : RtPre rt (7824 + S) σ m
  tables : TablesAt m (7824 + S) standardTables
  regions : RegionsRo σ m (7824 + S) [] (tableRegions standardTables)

/-- **The function's own run** from the place `p` to the place `n` of the execution `t`, `m` the entry's state: own steps that do not write the runtime's memory or `whirRo`, and calls that return with `CallOk`. -/
abbrev WhirRun [Host] (rt : Runtime) (S k : Nat) (m : MachineData) (t : Nat → MachineState) (p : Nat) (σ₀ : RtState) (n : Nat) (σ : RtState) : Prop :=
  OwnRun code k WhirBody (StoreOff whirRo) (CallOk rt (whirStack S m) whirRo) t p σ₀ n σ

/-- The runtime and the function's memory in `d`, in a run whose entry's state is `m`: the stack is mapped and not the runtime's, `whirRo` is not the runtime's and holds what it held at the entry, and the runtime is in the state `σ`. -/
structure RunAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (d : DataMem) : Prop where
  stack : ∀ q, whirStack S m q → (d.get? q).isSome ∧ ¬ σ.own q
  ro : ∀ q, whirRo q → ¬ σ.own q ∧ d.get? q = m.dmem.get? q
  rt : RtAt rt σ d

/-- **The call of `standard`** at `4654`, reached from the state `m` at `4636`: the callee's entry with its registers, and memory changed only in the frame and the call's return slot. -/
structure StandardCall [Host] (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! standardLabel
  ret : retOf st.data = Host.addrOf (k + 4655)
  rsp : rspOf st.data = rspOf m - 8#64
  r13 : reg st.data .r13 = BitVec.ofNat 64 1
  rdi : reg st.data .rdi = rspOf m + BitVec.ofNat 64 1168
  rsi : reg st.data .rsi = UnOp.apply .bsr .W64 (reg m .r10)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  same : SameOutside m.dmem st.data.dmem fun q ↦ (rspOf m).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 2880

/-- **The call of `standard` at `2499`** (`ligero_commit_ext`'s `AdditiveNttF64::standard`, inlined), reached from the state
`m` at `2496`: the callee's entry, the table's slot `1504(%rsp)` in RDI, the dimension RAX + R14 in RSI, and memory
changed only in the frame and the call's return slot. -/
structure RetainedCall [Host] (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! standardLabel
  ret : retOf st.data = Host.addrOf (k + 2500)
  rsp : rspOf st.data = rspOf m - 8#64
  rdi : reg st.data .rdi = rspOf m + BitVec.ofNat 64 1504
  rsi : reg st.data .rsi = reg m .rax + reg m .r14
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  same : SameOutside m.dmem st.data.dmem fun q ↦ (rspOf m).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 2880

end

public section

/-- **No instruction of the function's body writes RSP or the direction flag, or returns.** -/
theorem whirBody_flat : FlatOn code WhirBody :=
  ((flatOn_of_part (by decide +kernel)).or (flatOn_of_part (by decide +kernel))).or (flatOn_of_part (by decide +kernel))

/-- The place of the highest bit of a word of at least 2. -/
theorem bsr_bounds {x : BitVec 64} (h : 2 ≤ x.toNat) : 1 ≤ (UnOp.apply .bsr .W64 x).toNat ∧ (UnOp.apply .bsr .W64 x).toNat ≤ 63 := by
  have e : UnOp.apply .bsr .W64 x = 63#64 - x.clz := by
    simp only [UnOp.apply, low_W64, ext_W64]
    rfl
  have h1 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have h2 : x.clz.toNat ≤ 62 := by
    refine Classical.byContradiction fun hn ↦ ?_
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 64 - x.clz.toNat ≤ 1 by omega)
    omega
  rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))]
  simp only [BitVec.toNat_ofNat]
  omega

section stack
variable [Host] {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {m m' : MachineData} {d d' : DataMem}

omit [Host] in
/-- The function's stack, by its lowest and its highest address. -/
private theorem mem_stack (hst : StackOk m (7824 + S)) {q : BitVec 64} : whirStack S m q ↔ (rspOf m).toNat - (7824 + S) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  obtain ⟨h1, h2, -⟩ := hst
  have := q.isLt
  have := (rspOf m).isLt
  have hlo : (rspOf m - BitVec.ofNat 64 (7824 + S)).toNat = (rspOf m).toNat - (7824 + S) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) h1)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold whirStack scratchRet InRange
  rw [BitVec.toNat_sub, hlo]
  omega

/-- The runtime's GOT slots and the tables are off the stack. -/
private theorem ro_off_stack (he : WhirEntry rt S σ₀ m) {q : BitVec 64} (h : whirRo q) : ¬ whirStack S m q := by
  rcases h with ⟨l, hl, i, hi, rfl⟩ | ⟨r, hr, i, hi, rfl⟩
  · exact he.rt.2.2.2.2.2 l hl i hi
  · rw [mem_stack he.rt.1]
    obtain ⟨hnw, hap⟩ := ((he.regions.2.1 r hr).1)
    have h1 := he.rt.1.1
    have h2 := he.rt.1.2.1
    have hlo : (rspOf m - BitVec.ofNat 64 (7824 + S)).toNat = (rspOf m).toNat - (7824 + S) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) h1)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [hlo] at hap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The entry's state. -/
private theorem WhirEntry.runAt (he : WhirEntry rt S σ₀ m) : RunAt rt S σ₀ m m.dmem where
  stack q hq := ⟨mapped_of_scratchRet he.rt.1 hq, he.rt.2.2.2.1 q hq⟩
  ro q hq := ⟨by
    rcases hq with ⟨l, hl, i, hi, rfl⟩ | ⟨r, hr, i, hi, rfl⟩
    · exact (he.rt.2.2.2.2.1.1 l hl).2.2 i hi
    · exact (he.regions.2.1 r hr).2.1 i hi, rfl⟩
  rt := ⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩

/-- `whirRo` is mapped at the entry. -/
private theorem ro_mapped (he : WhirEntry rt S σ₀ m) {q : BitVec 64} (h : whirRo q) : (m.dmem.get? q).isSome := by
  rcases h with ⟨l, hl, i, hi, rfl⟩ | ⟨r, hr, i, hi, rfl⟩
  · exact (he.rt.2.2.2.2.1.1 l hl).1.1 i hi
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    exact (he.tables t ht).2.1 i hi

/-- Writes in the stack keep all of it. -/
private theorem RunAt.write (he : WhirEntry rt S σ₀ m) (h : RunAt rt S σ m d) (hk : Kept d d') (hs : SameOutside d d' (whirStack S m)) : RunAt rt S σ m d' where
  stack q hq := ⟨hk q (h.stack q hq).1, (h.stack q hq).2⟩
  ro q hq := ⟨(h.ro q hq).1, (hs q (ro_off_stack he hq)).trans (h.ro q hq).2⟩
  rt := h.rt.of_keep hk (fun p hp ↦ hs p fun hq ↦ (h.stack p hq).2 hp) fun l hl i hi ↦ hs _ (ro_off_stack he (.inl ⟨l, hl, i, hi, rfl⟩))

/-- **`StandardPre` at the call**, 7824 bytes below the entry's RSP, with the result in the frame. -/
private theorem RunAt.standardPre (he : WhirEntry rt S σ₀ m) (h : RunAt rt S σ m m'.dmem) (hdf : m'.df = false) (hsp : rspOf m' = rspOf m - BitVec.ofNat 64 7824)
    (hdi : reg m' .rdi = rspOf m - BitVec.ofNat 64 6648) (h1 : 1 ≤ (reg m' .rsi).toNat) (h63 : (reg m' .rsi).toNat ≤ 63) : StandardPre rt S σ (reg m' .rsi).toNat m' := by
  obtain ⟨hs1, hs2, hs3⟩ := he.rt.1
  have hal := he.align
  have hspn : (rspOf m').toNat = (rspOf m).toNat - 7824 := by
    rw [hsp]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))
  have hdin : (reg m' .rdi).toNat = (rspOf m).toNat - 6648 := by
    rw [hdi]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))
  have hbase : rspOf m' - BitVec.ofNat 64 S = rspOf m - BitVec.ofNat 64 (7824 + S) := by rw [hsp]; bv_omega
  have hlo : (rspOf m - BitVec.ofNat 64 (7824 + S)).toNat = (rspOf m).toNat - (7824 + S) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) hs1)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the callee's stack is a part of the function's
  have hsub : ∀ q, scratchRet m' S q → whirStack S m q := fun q hq ↦ by
    unfold scratchRet InRange at hq
    unfold whirStack scratchRet InRange
    rw [hbase] at hq
    omega
  have hoff : ∀ a n, OffStack m (7824 + S) a n → OffStack m' S a n := fun a n ⟨h2, h3⟩ ↦ ⟨h2, by
    unfold Apart at h3 ⊢
    rw [hbase]
    omega⟩
  -- the result is a part of the function's frame
  have hres : ∀ x < nttBytes, whirStack S m (reg m' .rdi + BitVec.ofNat 64 x) := fun x hx ↦ by
    unfold nttBytes at hx
    rw [mem_stack he.rt.1, toNat_add_ofNat _ _ (by omega), hdin]
    omega
  refine ⟨hdf, by omega, ⟨⟨by omega, by omega, fun x hx ↦ ?_⟩, h.rt.1, h.rt.2.1, fun q hq ↦ (h.stack q (hsub q hq)).2, h.rt.2.2,
    fun l hl i hi hq ↦ he.rt.2.2.2.2.2 l hl i hi (hsub _ hq)⟩, fun x hx ↦ (h.stack _ (hres x hx)).1, fun t ht ↦ ?_, ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun r hr ↦ ?_, fun r hr r' hr' ↦ ?_⟩, rfl, h1, h63⟩
  · refine (h.stack _ ?_).1
    rw [hbase, mem_stack he.rt.1, toNat_add_ofNat _ _ (by omega), hlo]
    omega
  · obtain ⟨⟨h2, h3⟩, h4, h5, h6⟩ := he.tables t ht
    have hro : ∀ x < t.2.length, whirRo ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 x) := fun x hx ↦ .inr ⟨_, List.mem_map_of_mem ht, x, hx, rfl⟩
    exact ⟨⟨fun x hx ↦ ((h.ro _ (hro x hx)).2).trans (h2 x hx), h3⟩, fun x hx ↦ by rw [(h.ro _ (hro x hx)).2]; exact h4 x hx, hoff _ _ ⟨h5, h6⟩⟩
  · obtain rfl := List.mem_singleton.1 hr
    refine ⟨⟨?_, ?_⟩, fun x hx ↦ (h.stack _ (hres x hx)).2, fun l hl i hi hq ↦ he.rt.2.2.2.2.2 l hl i hi ?_⟩
    · show (reg m' .rdi).toNat + 48 ≤ 2 ^ 64
      omega
    · unfold Apart
      rw [hbase, hlo, hdin]
      omega
    · obtain ⟨x, hx, e⟩ := InRange.offset hq
      rw [← e]
      exact hres x hx
  · exact ⟨hoff _ _ (he.regions.2.1 r hr).1, fun x hx ↦ (h.ro _ (.inr ⟨r, hr, x, hx, rfl⟩)).1, (he.regions.2.1 r hr).2.2⟩
  · obtain rfl := List.mem_singleton.1 hr'
    have h2 := (he.regions.2.1 r hr).1.2
    unfold Apart nttBytes at *
    rw [hlo] at h2
    rw [hdin]
    omega

/-- **`StandardPre` at a call**, 7824 bytes below the entry's RSP, with the result `o` bytes below the entry's RSP, in the
frame above the callee's stack. -/
private theorem RunAt.standardPre_at (he : WhirEntry rt S σ₀ m) (h : RunAt rt S σ m m'.dmem) (hdf : m'.df = false)
    (hsp : rspOf m' = rspOf m - BitVec.ofNat 64 7824) {o : Nat} (ho1 : 48 ≤ o) (ho2 : o ≤ 7816)
    (hdi : reg m' .rdi = rspOf m - BitVec.ofNat 64 o) (h1 : 1 ≤ (reg m' .rsi).toNat) (h63 : (reg m' .rsi).toNat ≤ 63) :
    StandardPre rt S σ (reg m' .rsi).toNat m' := by
  obtain ⟨hs1, hs2, hs3⟩ := he.rt.1
  have hal := he.align
  have hspn : (rspOf m').toNat = (rspOf m).toNat - 7824 := by
    rw [hsp]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))
  have hdin : (reg m' .rdi).toNat = (rspOf m).toNat - o := by
    have ho : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
    have hle : (BitVec.ofNat 64 o).toNat ≤ (rspOf m).toNat := by rw [ho]; omega
    rw [hdi, BitVec.toNat_sub_of_le (BitVec.le_def.2 hle), ho]
  have hbase : rspOf m' - BitVec.ofNat 64 S = rspOf m - BitVec.ofNat 64 (7824 + S) := by rw [hsp]; bv_omega
  have hlo : (rspOf m - BitVec.ofNat 64 (7824 + S)).toNat = (rspOf m).toNat - (7824 + S) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) hs1)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : ∀ q, scratchRet m' S q → whirStack S m q := fun q hq ↦ by
    unfold scratchRet InRange at hq
    unfold whirStack scratchRet InRange
    rw [hbase] at hq
    omega
  have hoff : ∀ a n, OffStack m (7824 + S) a n → OffStack m' S a n := fun a n ⟨h2, h3⟩ ↦ ⟨h2, by
    unfold Apart at h3 ⊢
    rw [hbase]
    omega⟩
  have hres : ∀ x < nttBytes, whirStack S m (reg m' .rdi + BitVec.ofNat 64 x) := fun x hx ↦ by
    unfold nttBytes at hx
    rw [mem_stack he.rt.1, toNat_add_ofNat _ _ (by omega), hdin]
    omega
  refine ⟨hdf, by omega, ⟨⟨by omega, by omega, fun x hx ↦ ?_⟩, h.rt.1, h.rt.2.1, fun q hq ↦ (h.stack q (hsub q hq)).2, h.rt.2.2,
    fun l hl i hi hq ↦ he.rt.2.2.2.2.2 l hl i hi (hsub _ hq)⟩, fun x hx ↦ (h.stack _ (hres x hx)).1, fun t ht ↦ ?_, ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun r hr ↦ ?_, fun r hr r' hr' ↦ ?_⟩, rfl, h1, h63⟩
  · refine (h.stack _ ?_).1
    rw [hbase, mem_stack he.rt.1, toNat_add_ofNat _ _ (by omega), hlo]
    omega
  · obtain ⟨⟨h2, h3⟩, h4, h5, h6⟩ := he.tables t ht
    have hro : ∀ x < t.2.length, whirRo ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 x) := fun x hx ↦ .inr ⟨_, List.mem_map_of_mem ht, x, hx, rfl⟩
    exact ⟨⟨fun x hx ↦ ((h.ro _ (hro x hx)).2).trans (h2 x hx), h3⟩, fun x hx ↦ by rw [(h.ro _ (hro x hx)).2]; exact h4 x hx, hoff _ _ ⟨h5, h6⟩⟩
  · obtain rfl := List.mem_singleton.1 hr
    refine ⟨⟨?_, ?_⟩, fun x hx ↦ (h.stack _ (hres x hx)).2, fun l hl i hi hq ↦ he.rt.2.2.2.2.2 l hl i hi ?_⟩
    · show (reg m' .rdi).toNat + 48 ≤ 2 ^ 64
      omega
    · unfold Apart
      rw [hbase, hlo, hdin]
      omega
    · obtain ⟨x, hx, e⟩ := InRange.offset hq
      rw [← e]
      exact hres x hx
  · exact ⟨hoff _ _ (he.regions.2.1 r hr).1, fun x hx ↦ (h.ro _ (.inr ⟨r, hr, x, hx, rfl⟩)).1, (he.regions.2.1 r hr).2.2⟩
  · obtain rfl := List.mem_singleton.1 hr'
    have h2 := (he.regions.2.1 r hr).1.2
    unfold Apart nttBytes at *
    rw [hlo] at h2
    rw [hdin]
    omega

end stack

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {st : MachineState}

/-- **The prologue**: 9 instructions set RSP `7816` lower, and write only the frame. -/
theorem whir_prologue (hp : Placed code k) (hst : StackOk st.data (7824 + S)) (hpc : st.pc = Kraken.label! entryLabel) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + 10) ∧ rspOf st1.data = rspOf st.data - BitVec.ofNat 64 7816 ∧ st1.data.df = st.data.df ∧
      Kept st.data.dmem st1.data.dmem ∧ SameOutside st.data.dmem st1.data.dmem (whirStack S st.data)) st := by
  obtain ⟨h1, h2, h3⟩ := hst
  have hlo : (rspOf st.data - BitVec.ofNat 64 7816).toNat = (rspOf st.data).toNat - 7816 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))
  let env := Env.ofMachine st.data [(rspOf st.data - BitVec.ofNat 64 7816, 7824)] (fun _ ↦ 0) 0
  have key : ∀ (r : Nat) (b : BitVec 64) (s : Nat), env.regions[r]? = some (b, s) → r = 0 ∧ b = rspOf st.data - BitVec.ofNat 64 7816 ∧ s = 7824 := by
    intro r b s hr
    cases r with
    | zero => cases hr; exact ⟨rfl, rfl, rfl⟩
    | succ r => simp [env, Env.ofMachine] at hr
  have hwf : env.WFRo := by
    refine Env.WF.toWFRo ⟨fun r b s hr ↦ ?_, fun r b s hr j hj ↦ ?_, fun r r' b b' s s' hne hr hr' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := key r b s hr
      rw [hlo]
      omega
    · obtain ⟨-, rfl, rfl⟩ := key r b s hr
      have := h3 (8 + S + j) (by omega)
      rwa [show rspOf st.data - BitVec.ofNat 64 (7824 + S) + BitVec.ofNat 64 (8 + S + j) = rspOf st.data - BitVec.ofNat 64 7816 + BitVec.ofNat 64 j by bv_omega] at this
    · exact absurd ((key r b s hr).1.trans (key r' b' s' hr').1.symm) hne
  have hm : Match env (init [7824] [(.rsp, .ptr 0 7816)]) st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = rspOf st.data - BitVec.ofNat 64 7816 + BitVec.ofInt 64 7816
    rw [show BitVec.ofInt 64 7816 = BitVec.ofNat 64 7816 by decide, BitVec.sub_add_cancel]
  refine walk_then hp wWhirPrologue hwf ⟨trivial, trivial⟩ (hpc.trans (hp.label (j := 0) rfl)) hm ⟨fun st1 ⟨hm1, _, h⟩ ↦ .done _ ⟨h, ?_, hm1.df, hm1.kept_ro hwf, ?_⟩, trivial⟩
  · exact (hm1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  · refine (hm1.sameOutside_within hwf (lim := [(0, 0, 7824)]) (by decide +kernel)).mono fun q ⟨p, hp', b, sz, hb, h4, h5⟩ ↦ ?_
    obtain rfl := List.mem_singleton.1 hp'
    obtain ⟨-, rfl, rfl⟩ := key _ _ _ hb
    rw [mem_stack ⟨h1, h2, h3⟩]
    rw [hlo] at h4 h5
    dsimp only at h4 h5
    omega

/-- The place where the prologue ends, in an execution. -/
private theorem prologue_end (hp : Placed code k) {t : Nat → MachineState} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {i : Nat} (hpc : (t i).pc = Kraken.label! entryLabel) (hst : StackOk (t i).data (7824 + S)) :
    ∃ p, i ≤ p ∧ (t p).pc = Host.addrOf (k + 10) ∧ rspOf (t p).data = rspOf (t i).data - BitVec.ofNat 64 7816 ∧ (t p).data.df = (t i).data.df ∧
      Kept (t i).data.dmem (t p).data.dmem ∧ SameOutside (t i).data.dmem (t p).data.dmem (whirStack S (t i).data) :=
  (whir_prologue hp hst hpc).along_trace ht hbase rfl

omit [Host] in
/-- The frame at `4636`, from RSP `7816` below the entry's and the stack mapped. -/
private theorem frame_of_stack {m m0 : MachineData} (hst : StackOk m0 (7824 + S)) (hal : (rspOf m0).toNat % 16 = 8) (hsp : rspOf m = rspOf m0 - BitVec.ofNat 64 7816)
    (hmap : ∀ q, whirStack S m0 q → (m.dmem.get? q).isSome) : Frame m 2880 ∧ (rspOf m + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0 := by
  obtain ⟨h1, h2, h3⟩ := hst
  have hspn : (rspOf m).toNat = (rspOf m0).toNat - 7816 := by
    rw [hsp]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))
  have h8 : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 (by simp only [BitVec.toNat_ofNat]; omega))
  refine ⟨⟨by omega, by omega, fun x hx ↦ hmap _ ?_⟩, BitVec.eq_of_toNat_eq ?_⟩
  · rw [mem_stack ⟨h1, h2, h3⟩, toNat_add_ofNat _ _ (by omega), h8]
    omega
  · rw [BitVec.toNat_and, toNat_add_ofNat _ _ (by omega)]
    show _ &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- **The frame at each place of the function's own run**, from the entry: RSP is `7816` below the entry's and a multiple of 16, the direction flag is clear, and the stack is mapped and not the runtime's. `p` is the end of the prologue. -/
theorem whir_frame_from_entry (hp : Placed code k) {t : Nat → MachineState} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {i : Nat} (hpc : (t i).pc = Kraken.label! entryLabel) (hdf : (t i).data.df = false)
    (hal : (rspOf (t i).data).toNat % 16 = 8) (hst : StackOk (t i).data (7824 + S)) (hown : ∀ q, scratchRet (t i).data (7824 + S) q → ¬ σ₀.own q) :
    ∃ p, i ≤ p ∧ (t p).pc = Host.addrOf (k + 10) ∧
      ∀ {St : RtState → MachineData → MachineData → Prop} {Ca : RtState → RtState → MachineData → MachineData → Prop} {n : Nat} {σ : RtState},
        (∀ σ σ' m m', Ca σ σ' m m' → CallKeeps (whirStack S (t i).data) σ σ' m m') → OwnRun code k WhirBody St Ca t p σ₀ n σ →
        rspOf (t n).data = rspOf (t i).data - BitVec.ofNat 64 7816 ∧ (t n).data.df = false ∧ (∀ q, whirStack S (t i).data q → ((t n).data.dmem.get? q).isSome ∧ ¬ σ.own q) ∧
          Frame (t n).data 2880 ∧ (rspOf (t n).data + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0 := by
  obtain ⟨p, h1, h2, h3, h4, h5, -⟩ := prologue_end hp ht hbase hpc hst
  refine ⟨p, h1, h2, fun hCa h ↦ ?_⟩
  obtain ⟨h6, h7, h8⟩ := h.frame hp ht whirBody_flat hCa (h4.trans hdf) fun q hq ↦ ⟨h5 q (mapped_of_scratchRet hst hq), hown q hq⟩
  exact ⟨h6.trans h3, h7, h8, frame_of_stack hst hal (h6.trans h3) fun q hq ↦ (h8 q hq).1⟩

/-- **From directive `4636` to the call of `standard`**, with the call's registers and memory, or to one of the exits `.L…_1521` and `.L…_741`. -/
theorem whir_to_standard_call (hp : Placed code k) (hf : Frame st.data 2880) (hal : (rspOf st.data + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0)
    (hpc : st.pc = Host.addrOf (k + 4636)) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1521" ∨
      st1.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_741" ∨ StandardCall k st.data st1) st :=
  walk_then hp wToCall (siteEnv_wf (k := k) (i := 4655) hf) ⟨trivial, trivial, trivial, rfl, trivial⟩ hpc (siteSA_match hal)
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun st1 ⟨hm, hc, h⟩ ↦ .done _ (.inr (.inr {
        pc := h.1
        ret := h.2
        rsp := by
          rw [show rspOf st1.data = _ from hm.regs .rsp _ rfl]
          exact BitVec.add_zero _
        r13 := hm.regs .r13 (.lit 1) rfl
        rdi := by
          rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 1176) rfl]
          show rspOf st.data - BitVec.ofNat 64 8 + BitVec.ofInt 64 1176 = _
          rw [show BitVec.ofInt 64 1176 = BitVec.ofNat 64 1176 by decide]
          bv_omega
        rsi := by
          have h0 : reg st.data .r10 ≠ 0 := by simpa [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext] using hc.2.2.1
          rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ite (.cmp .eq .W64 (.reg .r10) (.lit 0)) (.reg .rbx) (.un .bsr .W64 (.reg .r10))) rfl]
          have h1 : (SBool.cmp .eq .W64 (.reg .r10) (.lit 0)).eval (siteEnv k 4655 2880 st.data) = false := by
            simpa [SBool.eval, Sym.eval, CmpOp.apply, low, ext] using h0
          rw [Sym.eval, h1]
          rfl
        df := hm.df
        kept := hm.kept_ro (siteEnv_wf hf)
        same := by
          have h8 : (rspOf st.data - BitVec.ofNat 64 8).toNat = (rspOf st.data).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 hf.1)
          refine (hm.sameOutside_within (siteEnv_wf hf) (lim := [(0, 0, 2888)]) (by decide +kernel)).mono fun q ⟨p, hp', b, sz, hb, h4, h5⟩ ↦ ?_
          obtain rfl := List.mem_singleton.1 hp'
          cases hb
          rw [h8] at h4 h5
          dsimp only at h4 h5
          have := hf.1
          omega })), trivial⟩

/-- **From directive `2496` to the call of `standard` at `2499`**, with the call's registers and memory. -/
theorem whir_to_retained_call (hp : Placed code k) (hf : Frame st.data 2880) (hpc : st.pc = Host.addrOf (k + 2496)) :
    Eventually (step1 Host.exe) (fun st1 ↦ RetainedCall k st.data st1) st :=
  walk_then hp wToRetained (siteEnv_wf (k := k) (i := 2500) hf) ⟨rfl, trivial⟩ hpc siteS_match
    ⟨fun st1 ⟨hm, _, h⟩ ↦ .done _ {
        pc := h.1
        ret := h.2
        rsp := by
          rw [show rspOf st1.data = _ from hm.regs .rsp _ rfl]
          exact BitVec.add_zero _
        rdi := by
          rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 1512) rfl]
          show rspOf st.data - BitVec.ofNat 64 8 + BitVec.ofInt 64 1512 = _
          rw [show BitVec.ofInt 64 1512 = BitVec.ofNat 64 1512 by decide]
          bv_omega
        rsi := by
          rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
          rfl
        df := hm.df
        kept := hm.kept_ro (siteEnv_wf hf)
        same := by
          have h8 : (rspOf st.data - BitVec.ofNat 64 8).toNat = (rspOf st.data).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 hf.1)
          refine (hm.sameOutside_within (siteEnv_wf hf) (lim := [(0, 0, 2888)]) (by decide +kernel)).mono fun q ⟨p, hp', b, sz, hb, h4, h5⟩ ↦ ?_
          obtain rfl := List.mem_singleton.1 hp'
          cases hb
          rw [h8] at h4 h5
          dsimp only at h4 h5
          have := hf.1
          omega }, trivial⟩

/-- **The first site, from the function's entry.** In each execution `t` that is at the function's entry at the place `i`, there is a place `p`, the end of the prologue, such that from each place `n` at directive `4636` to which the
function's own run comes from `p` (`WhirRun`), the machine comes to one of the exits, a stop in `standard`, the panic of a shift by `63`, or the call of `__rust_alloc_zeroed` with alignment `1` and its request. The premises on the frame, on
RSP and of `StandardPre` are the entry's (`WhirEntry`). `hr10`: at `4636`, R10 is at least 2. -/
theorem whir_site_shift_from_entry {q : Prop} (hspec : ∀ σ dim, SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)) (hp : Placed code k) {t : Nat → MachineState} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {i : Nat} (hpc : (t i).pc = Kraken.label! entryLabel)
    (he : WhirEntry rt S σ₀ (t i).data) :
    ∃ p, i ≤ p ∧ (t p).pc = Host.addrOf (k + 10) ∧ ∀ {n : Nat} {σ : RtState}, WhirRun rt S k (t i).data t p σ₀ n σ → (t n).pc = Host.addrOf (k + 4636) →
      2 ≤ (reg (t n).data .r10).toNat →
      Eventually (step1 Host.exe) (fun st' ↦
        st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1521" ∨
        st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_741" ∨ AllocStopIf q st' ∨
        st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1312" ∨
        st'.pc = Kraken.label! rustAllocLabel ∨
        st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
        ∃ m' : MachineData, ZeroedCall k 4888 m' st' ∧ zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1) (t n) := by
  have hst := he.rt.1
  obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := prologue_end hp ht hbase hpc hst
  have hsn : (rspOf (t i).data - BitVec.ofNat 64 7816).toNat = (rspOf (t i).data).toNat - 7816 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 (by have := hst.1; simp only [BitVec.toNat_ofNat]; omega))
  have hp0 : RunAt rt S σ₀ (t i).data (t p).data.dmem := he.runAt.write he h5 h6
  refine ⟨p, h1, h2, fun {n σ} h hn hr10 ↦ ?_⟩
  -- the frame, the runtime and the tables at `4636`
  have hF : ∀ q, whirStack S (t i).data q ∨ whirRo q → ((t p).data.dmem.get? q).isSome ∧ ¬ σ₀.own q := fun q hq ↦
    hq.elim (hp0.stack q) fun hq ↦ ⟨h5 q (ro_mapped he hq), (hp0.ro q hq).1⟩
  obtain ⟨h7, h8, h9⟩ := h.frame hp ht whirBody_flat (fun _ _ _ _ h ↦ h.1) (h4.trans he.df) hF
  have h10 := h.runtime hp ht whirBody_flat (h4.trans he.df) hF hp0.rt (fun l hl i hi ↦ .inl ⟨l, hl, i, hi, rfl⟩) fun q hq ↦ by
    have hs : whirStack S (t i).data q := by
      obtain ⟨x, hx, rfl⟩ := InRange.offset hq
      have := hst.1
      have := hst.2.1
      have h8 : (rspOf (t p).data - 8#64).toNat = (rspOf (t p).data).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h3, hsn]; simp only [BitVec.toNat_ofNat]; omega))
      rw [mem_stack hst, toNat_add_ofNat _ _ (by omega), h8, h3, hsn]
      omega
    exact ⟨hs, fun hr ↦ ro_off_stack he hr hs⟩
  have hsp : rspOf (t n).data = rspOf (t i).data - BitVec.ofNat 64 7816 := h7.trans h3
  have hrun : RunAt rt S σ (t i).data (t n).data.dmem := ⟨fun q hq ↦ h9 q (.inl hq), fun q hq ↦ ⟨(h9 q (.inr hq)).2, (h10.2 q hq).trans (hp0.ro q hq).2⟩, h10.1⟩
  obtain ⟨hf, hal⟩ := frame_of_stack hst he.align hsp fun q hq ↦ (hrun.stack q hq).1
  -- the call of `standard`
  refine eventually_trans _ _ _ _ (whir_to_standard_call hp hf hal hn) ?_
  rintro st1 (h | h | hc)
  · exact .done _ (.inl h)
  · exact .done _ (.inr (.inl h))
  have hin : ∀ q : BitVec 64, (rspOf (t n).data).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf (t n).data).toNat + 2880 → whirStack S (t i).data q := fun q hq ↦ by
    have := hst.1
    rw [hsp, hsn] at hq
    rw [mem_stack hst]
    omega
  have hrun1 : RunAt rt S σ (t i).data st1.data.dmem := hrun.write he hc.kept (hc.same.mono hin)
  obtain ⟨hd1, hd2⟩ := bsr_bounds hr10
  rw [← hc.rsi] at hd1 hd2
  have hpre : StandardPre rt S σ (reg st1.data .rsi).toNat st1.data :=
    hrun1.standardPre he (hc.df.trans h8) (by rw [hc.rsp, hsp]; bv_omega) (by rw [hc.rdi, hsp]; bv_omega) hd1 hd2
  refine eventually_trans _ _ _ st1 (standard_return hspec hc.pc hpre) ?_
  rintro st2 (⟨hpc2, hrsp2, hsaved⟩ | hstop)
  · have hr2 : rspOf st2.data = rspOf (t n).data := by rw [hrsp2, hc.rsp, BitVec.sub_add_cancel]
    have hf2 : Frame st2.data 2464 := by
      refine ⟨by rw [hr2]; exact hf.1, by rw [hr2]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hf.2.1, fun x hx ↦ ?_⟩
      have h8 : (rspOf (t n).data - BitVec.ofNat 64 8).toNat = (rspOf (t n).data).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 hf.1)
      have hx' := hin (rspOf (t n).data - BitVec.ofNat 64 8 + BitVec.ofNat 64 x) (by
        have := hf.1
        have := hf.2.1
        rw [toNat_add_ofNat _ _ (by omega), h8]
        omega)
      rw [hr2]
      exact hsaved.2 _ (fun hh ↦ hh.elim (hrun1.stack _ hx').2 False.elim) (hrun1.stack _ hx').1
    exact (whir_site_shift_from_standard hp hf2 (hpc2.trans hc.ret) ((hsaved.1 .r13 rfl).trans hc.r13)).mono fun _ h ↦ .inr (.inr (.inr h))
  · exact .done _ (.inr (.inr (.inl hstop)))

/-- **The retained constructor's cut**: `ligero_commit_ext`'s `AdditiveNttF64::standard(log_msg_cols + log_inv_rate)`,
inlined at directive `2499`, whose table `LigeroWitness` keeps for the opening. In each execution `t` at the function's
entry at the place `i`, there is a place `p`, the end of the prologue, such that from each place `n` at directive `2496`
to which the function's own run comes from `p` (`WhirRun`), the machine stops in `standard`, or comes back to `2500`
with RSP as at `2496` and `standard`'s return (`StandardPost`) from the call's state `m1`: the table of
`standard(RAX + R14)` at the frame's slot `1504(%rsp)`, its buffers fresh heap blocks.

`StandardPre` at the call is derived from the entry (`WhirEntry`), as `whir_site_shift_from_entry` does at `4654`.
Open: the dimension RAX + R14 at `2496` between `1` and `63` (`hd1`, `hd63`), and the run (`WhirRun`) up to `2496`, which
the function's proof has to give. -/
theorem whir_retained_standard_cut {q : Prop} (hspec : ∀ σ dim, SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)) (hp : Placed code k) {t : Nat → MachineState} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp)
    {i : Nat} (hpc : (t i).pc = Kraken.label! entryLabel) (he : WhirEntry rt S σ₀ (t i).data) :
    ∃ p, i ≤ p ∧ (t p).pc = Host.addrOf (k + 10) ∧ ∀ {n : Nat} {σ : RtState}, WhirRun rt S k (t i).data t p σ₀ n σ →
      (t n).pc = Host.addrOf (k + 2496) →
      1 ≤ (reg (t n).data .rax + reg (t n).data .r14).toNat → (reg (t n).data .rax + reg (t n).data .r14).toNat ≤ 63 →
      Eventually (step1 Host.exe) (fun st' ↦ AllocStopIf q st' ∨ ∃ m1 : MachineData,
        st'.pc = Host.addrOf (k + 2500) ∧ rspOf st'.data = rspOf (t n).data ∧
        reg m1 .rdi = rspOf (t n).data + BitVec.ofNat 64 1504 ∧
        StandardPost rt S σ (reg (t n).data .rax + reg (t n).data .r14).toNat m1 st'.data) (t n) := by
  have hst := he.rt.1
  obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := prologue_end hp ht hbase hpc hst
  have hsn : (rspOf (t i).data - BitVec.ofNat 64 7816).toNat = (rspOf (t i).data).toNat - 7816 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 (by have := hst.1; simp only [BitVec.toNat_ofNat]; omega))
  have hp0 : RunAt rt S σ₀ (t i).data (t p).data.dmem := he.runAt.write he h5 h6
  refine ⟨p, h1, h2, fun {n σ} h hn hd1 hd63 ↦ ?_⟩
  have hF : ∀ q, whirStack S (t i).data q ∨ whirRo q → ((t p).data.dmem.get? q).isSome ∧ ¬ σ₀.own q := fun q hq ↦
    hq.elim (hp0.stack q) fun hq ↦ ⟨h5 q (ro_mapped he hq), (hp0.ro q hq).1⟩
  obtain ⟨h7, h8, h9⟩ := h.frame hp ht whirBody_flat (fun _ _ _ _ h ↦ h.1) (h4.trans he.df) hF
  have h10 := h.runtime hp ht whirBody_flat (h4.trans he.df) hF hp0.rt (fun l hl i hi ↦ .inl ⟨l, hl, i, hi, rfl⟩) fun q hq ↦ by
    have hs : whirStack S (t i).data q := by
      obtain ⟨x, hx, rfl⟩ := InRange.offset hq
      have := hst.1
      have := hst.2.1
      have h8 : (rspOf (t p).data - 8#64).toNat = (rspOf (t p).data).toNat - 8 := BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h3, hsn]; simp only [BitVec.toNat_ofNat]; omega))
      rw [mem_stack hst, toNat_add_ofNat _ _ (by omega), h8, h3, hsn]
      omega
    exact ⟨hs, fun hr ↦ ro_off_stack he hr hs⟩
  have hsp : rspOf (t n).data = rspOf (t i).data - BitVec.ofNat 64 7816 := h7.trans h3
  have hrun : RunAt rt S σ (t i).data (t n).data.dmem := ⟨fun q hq ↦ h9 q (.inl hq), fun q hq ↦ ⟨(h9 q (.inr hq)).2, (h10.2 q hq).trans (hp0.ro q hq).2⟩, h10.1⟩
  obtain ⟨hf, -⟩ := frame_of_stack hst he.align hsp fun q hq ↦ (hrun.stack q hq).1
  refine eventually_trans _ _ _ _ (whir_to_retained_call hp hf hn) ?_
  intro st1 hc
  have hin : ∀ q : BitVec 64, (rspOf (t n).data).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf (t n).data).toNat + 2880 → whirStack S (t i).data q := fun q hq ↦ by
    have := hst.1
    rw [hsp, hsn] at hq
    rw [mem_stack hst]
    omega
  have hrun1 : RunAt rt S σ (t i).data st1.data.dmem := hrun.write he hc.kept (hc.same.mono hin)
  rw [← hc.rsi] at hd1 hd63
  have hpre : StandardPre rt S σ (reg st1.data .rsi).toNat st1.data :=
    hrun1.standardPre_at he (hc.df.trans h8) (by rw [hc.rsp, hsp]; bv_omega) (o := 6312) (by decide) (by decide)
      (by rw [hc.rdi, hsp]; bv_omega) hd1 hd63
  obtain ⟨m1, pc1⟩ := st1
  obtain rfl : pc1 = _ := hc.pc
  refine (hspec σ _ m1 hpre).mono fun st2 h2 ↦ h2.elim (fun ⟨e1, e2, e3⟩ ↦ .inr ⟨m1, e1.trans hc.ret, ?_, hc.rdi, ?_⟩) .inl
  · rw [e2, hc.rsp, BitVec.sub_add_cancel]
  · have e4 : reg m1 .rsi = reg (t n).data .rax + reg (t n).data .r14 := hc.rsi
    rw [e4] at e3
    exact e3

end

#guard_axioms whirBody_flat
#guard_axioms whir_prologue
#guard_axioms whir_frame_from_entry
#guard_axioms whir_to_standard_call
#guard_axioms whir_site_shift_from_entry
#guard_axioms whir_to_retained_call
#guard_axioms whir_retained_standard_cut

end ProverX64V3Clmul.Runtime.ZeroedSite
