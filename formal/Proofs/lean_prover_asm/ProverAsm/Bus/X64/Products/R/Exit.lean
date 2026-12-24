module

public import ProverAsm.Bus.X64.Products.R.Pushed
public import ProverAsm.Bus.X64.Products.R.Loop
public import ProverAsm.Bus.X64.Products.BL.Disp
public import ProverAsm.Bus.X64.Products.BIN.Walks

/-!
# `gkr::prove_products_with`: `LH`'s exits

At `push2` the root of tree 2 is pushed and the three roots stored at `2944(%rsp)`, the layers'
loop's values (`ValuesAt`, `values_at`); then the values' length (ghost 423, `328(%rsp)`) decides:

- `push2_bin`: at least two leaves, `D ≥ 1`, into `BIN`'s entry (`PBin`: what remains of
  `productsA` is `afterRoots`, the values the roots);
- `push2_res`: fewer, `D = 0`, into `RET`'s `res` with the empty point (`PRes`: the walk done at
  the leaves, the point's `Vec` (ghosts 150, 151) and its length at `80(%rsp)`, the values at 2944).
  `res`'s new region is the result (own region 0, the entry's RDI, `res_apart`).
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Bus.X64.Coarsen (load_usize)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **At `BIN`'s entry** (`bin`), the transcript at the sponge `sp` after the bytes `bytes`: `PR`
with `afterRoots` left, `D ≥ 1`, the roots at `2944(%rsp)` (the first two equal). -/
def PBin [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (afterRoots a) sp bytes sp g d ∧ 0 < a.D ∧
    EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) [root a 0, root a 0, root a 2]

/-- **At `RET`'s entry** (`res`), the walk at the state `s`, the transcript at the sponge `sp` after
the bytes `bytes`: `PR` with the walk done (`fromLayer a 0 s`) and the point's `Vec` (ghosts 150,
151) holding `s.point` (`PointAt`), its length at `80(%rsp)`, the values at `2944(%rsp)`, three of
them; the point's pointer nonzero and 8-aligned, as the result's `Vec` asks. -/
def PRes [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (s : GkrState) (sp : Sponge)
    (bytes : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a 0 s) sp bytes sp g d
      (fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) s.point σ g d) (some 0) ∧
    UsizeAt d.dmem (off (g 24) 80) s.point.length ∧ EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) s.values ∧
    g 151 ≠ 0 ∧ (g 151).toNat % 8 = 0 ∧ s.values.length = 3

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- `PR` with other own facts `X`, which hold at every runtime state. -/
theorem PR.withX {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {d : MachineData} [Kraken.Labels] {X0 : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X0 L)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} (hX : ∀ σ, X σ g d) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d X L := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, -⟩ := h.rt
  exact ⟨h.base, h.D, h.D64, h.task, h.ones, h.rest, h.proofApart, h.callApart, σ, h1, h2, h3, h4, h5, h6, hX σ⟩

omit [Host] in
/-- An `E` and then more, 24 bytes on. -/
theorem esAt_cons {d : DataMem} {p : BitVec 64} {x : E} {xs : List E} (hnw : NoWrap p (24 * (xs.length + 1)))
    (hx : EsAt d p [x]) (hxs : EsAt d (p + BitVec.ofNat 64 24) xs) : EsAt d p (x :: xs) := by
  refine ⟨by simpa [Nat.mul_comm] using hnw, ?_⟩
  rw [List.flatMap_cons]
  have h1 := hx.2
  rw [LayoutTables.flatMap_one] at h1
  exact ProverAsm.Transcript.X64Tier.BytesAt.append h1 (by rw [LayoutTables.E_toBytes_length]; exact hxs.2)

/-- **The roots' values** at `2944(%rsp)` after a leaf that stores them (`ValuesAt`), their lanes
the cut's ghosts (`LaneVals`). -/
theorem values_at {A : Cut2} (hAs : Std A) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ P g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hv : ValuesAt Sy) (hla : LaneVals a g) :
    EsAt st'.data.dmem (g 24 + BitVec.ofNat 64 2944) [root a 0, root a 1, root a 2] := by
  obtain ⟨-, hl1, -⟩ := hA.p.1.loc
  have hr := (rspOf m0).isLt
  have h8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the word at `2944 + 8 q`: the lane ghost `135 + q` -/
  have hw : ∀ q < 9, UsizeAt st'.data.dmem (g 24 + BitVec.ofNat 64 (2944 + 8 * q)) (g (135 + q)).toNat := by
    intro q hq
    exact ProverAsm.Bus.X64.usizeAt_of_bytes (word_at hm h8 (by omega) (hv q hq))
  have hnw : ∀ n ≤ 3072, NoWrap (g 24) n := fun n hn => by unfold NoWrap; omega
  have e (o : Nat) (ho : o ≤ 3072) : (g 24 + BitVec.ofNat 64 o).toNat = (g 24).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have hone : ∀ t : Fin 3, EsAt st'.data.dmem (g 24 + BitVec.ofNat 64 (2944 + 24 * t.val)) [root a t] := by
    intro t
    refine LayoutTables.esAt_of_limbs (by unfold NoWrap; rw [e _ (by omega)]; omega) fun j => ?_
    rw [addr_add, show 2944 + 24 * t.val + 8 * j.val = 2944 + 8 * (3 * t.val + j.val) by omega]
    have h := hw (3 * t.val + j.val) (by omega)
    rwa [← Nat.add_assoc, hla t j] at h
  have h0 := hone 0
  have h1 := hone 1
  have h2 := hone 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.add_zero] at h0 h1 h2
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h0 ?_
  rw [addr_add]
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h1 ?_
  rw [addr_add]
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h2 ⟨by unfold NoWrap; simp; omega, ?_⟩
  intro i hi
  simp at hi

omit [Host] in
/-- At least two values: `D ≥ 1`. -/
theorem log2Ceil_pos {n : Nat} (h : 2 ≤ n) : 0 < LeanVM.log2Ceil n := by
  simp [LeanVM.log2Ceil, LeanVM.bitLength, show n - 1 ≠ 0 by omega]

omit [Host] in
/-- Fewer than two values: `D = 0`. -/
theorem log2Ceil_zero {n : Nat} (h : n < 2) : LeanVM.log2Ceil n = 0 := by
  interval_cases n <;> rfl

/-- **`push2 → bin`**: the root of tree 2 pushed (`push_to`), the roots stored at 2944, at least two
values (`hcond`, the values' length ghost 423), so `D ≥ 1`: `PBin`. -/
theorem push2_bin (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push2
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) (afterRoots a) sp bytes g d) g st)
    (hm : Match (push2.envAt k g st.data) wkPush2.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + bin.i))
    (hcond : (SBool.cmp .ult .W64 (.var 423) (.lit 2)).not.eval (push2.envAt k g st.data) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) bin
      (fun g d => Base m0 g d ∧ PBin rt S σ0 m0 T pool wp cell dtpoff sc a
        (ProverAsm.Statement.Transcript.observed sp (root a 2)) (bytes ++ (root a 2).toBytes) g d)
      (gOf [] (push2.envAt k g st.data)) st' := by
  have hvals := hA.p.2.1.1.ones.2
  have h2 : 2 ≤ (g 423).toNat := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_true'] at hcond
    rw [BitVec.ult, decide_eq_false_iff_not] at hcond
    exact Nat.le_of_not_lt hcond
  have hD : 0 < a.D := by
    rw [hpre.2.2.2.2.2.2.2.1]; exact log2Ceil_pos (hvals ▸ h2)
  have hla := hA.p.2.1.2.1
  have hv := values_at cut2_std hA hm valsPush2.1 hla.1
  rw [← hla.2] at hv
  exact push_to hpre hS cut2_std cut2_std rfl rfl rfl cut3_task (by decide) cut3_task (by decide)
    (fun _ h => h.xlanes 2) hA hm hpc okPush2Bin (by decide) (fun _ _ => rfl) id pushedPush2.1 pushedPush2.2.1 (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)) fun hpr' _ => ⟨hpr', hD, hv⟩

omit [Host] in
/-- The result's region among the arguments'. -/
theorem res_mem : (reg m0 .rdi, productsBytes) ∈ a.regions m0 := by
  simp [ProductsArgs.regions]

/-- **The result's region** (at the entry's RDI): apart from the `Leaves`, none of the blocks the call
may free. -/
theorem res_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    Apart (reg m0 .rdi) 96 (reg m0 .rsi) 288 ∧
      ∀ i < 96, ¬InRegions (freedB a) (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := List.pairwise_append.mp hP
  have hPb := List.pairwise_append.mp hPa.1
  have hr := res_mem (m0 := m0) (a := a)
  have hr0 : (reg m0 .rdi, productsBytes) ∈ [(reg m0 .rdi, productsBytes), (reg m0 .rsi, 3 * leavesBytes)] :=
    List.mem_cons_self ..
  refine ⟨?_, fun i hi ⟨y, hy, hx⟩ => ?_⟩
  · have := (List.pairwise_cons.mp hPb.1).1 (reg m0 .rsi, 3 * leavesBytes) (List.mem_cons_self ..)
    unfold Apart at this ⊢
    unfold leavesBytes productsBytes at this
    exact this
  · have hap : Apart (reg m0 .rdi) productsBytes y.1 y.2 := by
      simp only [freedB, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hPa.2.2 _ (List.mem_append_left _ hr0) y hy
      · exact hPb.2.2 _ hr0 y (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hy)))
    exact not_both (region_ok hpre hr).1 (region_ok hpre (freed_mem hy)).1 hap (inRange_add_self hi) hx

omit [Host] in
theorem resσ_keep [Kraken.Labels] {env : Env} {j : Nat} (hj : j ≠ 150 ∧ j ≠ 151) :
    gOf [(150, .lit 0), (151, .lit 8)] env j = env.vars j := by
  have e : ([(150, .lit 0), (151, .lit 8)] : List (Nat × Sym)).lookup j = none := by
    simp [List.lookup, show (j == 150) = false by simp; omega, show (j == 151) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
/-- **A word a leaf leaves unwritten** in the local area (region 8) keeps the cut's value. -/
theorem usize_unwritten [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {b : BitVec 64} (h8 : env.regions[8]? = some (b, 3072)) {o n : Nat} (ho : o + 8 ≤ 3072)
    (hn : ∀ t < 8, findWrite 8 (o + t) Sy.mem = none) (h : UsizeAt env.mem0 (off b o) n) :
    UsizeAt d.dmem (off b o) n := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : i < 8 := by
    simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hi
  rw [off, addr_add, hm.mem 8 b 3072 h8 (o + i) (by omega)]
  unfold memByte
  rw [hn i hi', ← addr_add]
  exact h.2 i hi

/-- **`push2 → res`**: the root of tree 2 pushed (`push_to`), the roots stored at 2944, fewer than two
values (`hcond`), so `D = 0`: `PRes` with the empty point (cap `0`, pointer `8`, length `0` at 80);
the result the new region (own region 0, the entry's RDI). -/
theorem push2_res (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push2
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) (afterRoots a) sp bytes g d) g st)
    (hm : Match (push2.envAt k g st.data) wkPush2.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + res.i))
    (hcond : (SBool.cmp .ult .W64 (.var 423) (.lit 2)).not.eval (push2.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) res
      (fun g d => Base m0 g d ∧ PRes rt S σ0 m0 T pool wp cell dtpoff sc a ⟨[root a 0, root a 0, root a 2], []⟩
        (ProverAsm.Statement.Transcript.observed sp (root a 2)) (bytes ++ (root a 2).toBytes) g d)
      (gOf [(150, .lit 0), (151, .lit 8)] (push2.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hfx := hA.fixed
  have hvals := hA.p.2.1.1.ones.2
  let env := push2.envAt k g st.data
  let g' := gOf [(150, .lit 0), (151, .lit 8)] env
  have hg : ∀ j, j ≠ 150 ∧ j ≠ 151 → g' j = g j := fun j hj => resσ_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have h2 : (g 423).toNat < 2 := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_false'] at hcond
    rw [BitVec.ult, decide_eq_true_eq] at hcond
    exact hcond
  have hD : a.D = 0 := by rw [hpre.2.2.2.2.2.2.2.1]; exact log2Ceil_zero (hvals ▸ h2)
  have hla := hA.p.2.1.2.1
  have hv := values_at cut2_std hA hm valsPush2.2 hla.1
  rw [← hla.2] at hv
  have hAs : Std push2 := cut2_std
  have hBs : Std res := cut2_std
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = push2.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the point's length `0` at 80 -/
  have h80 : UsizeAt st'.data.dmem (off (g 24) 80) 0 := by
    have hu := ProverAsm.Bus.X64.usizeAt_of_bytes (word_at hm h8 (off := 80) (by omega) resPush2.1)
    rw [show (Sym.lit 0).eval env = 0#64 from rfl] at hu
    exact hu
  /- the result's word at 2912: the result's pointer (ghost 5) -/
  have h2912 : UsizeAt st'.data.dmem (off (g 24) 2912) (g 5).toNat :=
    usize_unwritten hm h8 (by omega) resPush2.2
      (BL.known_usize hA (by rfl) (o := 2912) (v := .var 5) (by decide))
  have h5 : g 5 = reg m0 .rdi := hfx.regs .rdi
  have hr := res_mem (m0 := m0) (a := a)
  have hRr : ∀ i < 96, InRegions (a.regions m0) (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    ⟨_, hr, inRange_add_self hi⟩
  obtain ⟨hL, hF⟩ := res_apart hpre
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  refine push_to hpre hS cut2_std cut2_std rfl rfl rfl cut3_task (by decide) cut3_task (by decide)
    (fun _ h => h.xlanes 2) hA hm hpc okPush2Res (by decide) (fun j hj => hg j (by omega))
    (fun h => ⟨fun t j => by rw [resσ_keep (by have := t.isLt; have := j.isLt; omega)]; exact h.1 t j, h.2⟩)
    pushedPush2.2.2.1 pushedPush2.2.2.2 ?_ ?_
    (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)) fun hpr' _ => ⟨?_, ?_, ?_, by show (8#64 : BitVec 64) ≠ 0; decide,
        by show (8#64 : BitVec 64).toNat % 8 = 0; rfl, rfl⟩
  · -- the new region: the result, an argument's
    intro r hr25 b n hrb
    change (res.regions g')[r]? = some (b, n) at hrb
    have hr26 : r < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt hrb
    obtain rfl : r = 25 := by omega
    rw [regions_some (show res.rs[25]? = some (5, 96) from rfl)] at hrb
    obtain ⟨hb5, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : b = reg m0 .rdi := hb5.symm.trans ((hgg 5 (.inl (by omega))).trans h5)
    refine ⟨fun i hi => hm.kept_ro hA.wf _ (hA.kept _ (hpre.2.2.2.2.1 i hi)), (region_ok hpre hr).1,
      fun r2 b2 n2 hne hrb2 _ => ?_, fun _ i hi hout => ?_, fun h => absurd h (by decide)⟩
    · change (res.regions g')[r2]? = some (b2, n2) at hrb2
      have hr2 : r2 < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt hrb2
      rcases (show r2 < 24 ∨ r2 = 24 by omega) with h24 | rfl
      · exact arg_apart_base hpre hS hAs hBs hA hgg hb' (by decide) hRr (region_ok hpre hr).2 hL h24 hrb2
      · rw [show (res.regions g')[24]? = some (g' taskG, 1) from cut3_task _] at hrb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
        refine LayoutTables.apart_of_sep (Q := InRegions (a.regions m0)) (by decide) Nat.one_pos hRr fun i hi hx => ?_
        obtain rfl : i = 0 := by omega
        rw [hg taskG (by decide), hA.p.2.1.1.task, BitVec.add_zero] at hx
        exact task_not_heapy hpre (.inr (.inr (.inl hx)))
    · have hs := pre_stack hpre
      have hS0 := hs.1
      rcases hout with h | h | h | h | h
      · exact regions_not_own hpre (hRr i hi) h
      · rw [below_iff hs (by omega)] at h
        exact regions_not_stack hpre (hRr i hi) ((scratchRet_iff hs).mpr ⟨h.1, by omega⟩)
      · exact hF i hi h
      · exact line_not_regions hpre h hr (inRange_add_self hi)
      · exact ParkerW.not_regions hpre h hr (inRange_add_self hi)
  · -- the alias: the result's pointer at 2912
    intro q hq
    simp only [cut2, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    let env' := res.envAt k g' st'.data
    have h8' : env'.regions[8]? = some (g 24, 3072) := by
      rw [show env'.regions = res.regions g' from rfl, hBs.region g' (by decide),
        ← show g' 24 = g 24 from hgg 24 (.inl (by omega))]; rfl
    show (Sym.load 8 2912 8).eval env' = env'.base (own 0) + BitVec.ofInt 64 0
    rw [Env.base_eq (show env'.regions[own 0]? = _ from regions_some (show res.rs[own 0]? = some (5, 96) from rfl)),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show g' 5 = g 5 from hgg 5 (.inl (by omega))]
    show env'.load 8 2912 8 = g 5
    rw [load_usize h8' h2912, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · -- `PR` at the leaves: the walk done, the empty point
    refine (show fromLayer a 0 ⟨[root a 0, root a 0, root a 2], []⟩ = afterRoots a by
      rw [afterRoots_eq, hD]) ▸ (hpr'.withX fun σ => ?_).below 0
    exact PointAt.empty (g' 151) σ g' st'.data
  · show UsizeAt st'.data.dmem (off (g' 24) 80) 0
    rw [show g' 24 = g 24 from hgg 24 (.inl (by omega))]; exact h80
  · show EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) [root a 0, root a 0, root a 2]
    rw [show g' 24 = g 24 from hgg 24 (.inl (by omega))]; exact hv

omit [Host] in
theorem lpσ_keep [Kraken.Labels] {env : Env} {j : Nat} (hj : j < 150 ∨ 153 < j) :
    gOf [(150, .lit 0), (151, .lit 8), (152, .var 26), (153, .lit 0)] env j = env.vars j := by
  have e : ([(150, .lit 0), (151, .lit 8), (152, .var 26), (153, .lit 0)] : List (Nat × Sym)).lookup j = none := by
    simp [List.lookup, show (j == 150) = false by simp; omega, show (j == 151) = false by simp; omega,
      show (j == 152) = false by simp; omega, show (j == 153) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

/-- **`bin → lp`**: into the layers' loop at the layer `D` (ghost 152) with the empty point (`PLoop`
at the walk's state from the roots, `afterRoots_eq`); the leaf writes only the stack, not the values
at 2944. -/
theorem bin_lp (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) bin
      (fun g d => Base m0 g d ∧ PBin rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d) g st)
    (hm : Match (bin.envAt k g st.data) BIN.wkBin.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + lp.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) lp
      (fun g d => Base m0 g d ∧ PLoop rt S σ0 m0 T pool wp cell dtpoff sc a ⟨[root a 0, root a 0, root a 2], []⟩
        sp bytes g d)
      (gOf (srcσ BIN.wkBin.S0 BIN.σBinLp) (bin.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, hD, hv⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std bin := cut2_std
  have hok := BIN.okBinLp
  rw [BIN.binLp.1] at hok ⊢
  let env := bin.envAt k g st.data
  let g' := gOf [(150, .lit 0), (151, .lit 8), (152, .var 26), (153, .lit 0)] env
  have hg : ∀ j, j < 150 ∨ 153 < j → g' j = g j := fun j hj => lpσ_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have hso := hm.sameOutside_within hA.wf BIN.binLp.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk hR
  have h152 : g' 152 = g 26 := rfl
  have hDg : (g' 152).toNat = a.D := by rw [h152]; exact hpr.D
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = bin.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the values at 2944, unwritten -/
  have hv' : EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) [root a 0, root a 0, root a 2] := by
    rw [show g' 24 = g 24 from hgg 24 (.inl (by omega))]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length] at hi; simpa using hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.binLp.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some (show bin.rs[own 0]? = some (3, 288) from rfl)
  refine pstep hpre hS hAs cut2_std hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨?_, by rw [hDg]; exact hD, by rw [hDg], rfl, hv', .inl hDg, by rw [hDg]; simp, fun _ => rfl, rfl⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show bin.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := bin) hrb) (by decide)
  · rw [hDg, ← afterRoots_eq]
    refine PR.below ?_ a.D
    exact hpr'.withX fun σ => PointAt.empty _ σ g' st'.data

end

end

end ProverAsm.Bus.X64.Products.R
