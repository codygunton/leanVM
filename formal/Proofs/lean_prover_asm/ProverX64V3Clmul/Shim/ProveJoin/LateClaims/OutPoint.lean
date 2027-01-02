module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutCallees
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Table
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Ends
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutWalks
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Grow
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Room
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.Products.Slots.Tramp.Head
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The output claim's point and weights

- `OutUse`: what this part of the code calls.
- `out_point`: 5585 to 5622, the copy of the KECCAK table's point in a block of its own.
- `out_weights`: 5622 to 5697, the 36 first elements of the table of the seven in a new block, `weights_of` them, and the free of that block.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Bus.TableInputs (bufBlock)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' RoAt clear)
open ProverAsm.Verifier.X64 (WeightsSpec WindowFnSpec WindowTableAt WindowsFit weightsTables weightsAligned weightsOfLabel)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **A window function `f` of `weights_of`**, its table of `N` words' windows at `Ta`, and that table and `weights_of`'s constants in read-only data. -/
structure WinUse [Host] (S Sf : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (m0 : MachineData) (Ta : BitVec 64) (f : Label) (wins : Nat → List Window) (N len : Nat) : Prop where
  fn : WindowFnSpec Sf Ta wins N f
  ro : RoAt S σ T pool wp tb cell sc blocks [] m0 ((Ta, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables)
  got : ∀ r ∈ (Ta, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables, 0 < r.2 ∧ GotApart r.1 r.2
  table : ∀ d : DataMem, (∀ q, InRange Ta (72 * N) q → d.get? q = m0.dmem.get? q) → WindowTableAt d Ta wins N
  fit : WindowsFit wins N len

/-- **What the output claim's part of the code calls.** -/
structure OutUse [Host] (rt : Runtime) (S Sr Sf : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (m0 : MachineData) (To Ti : BitVec 64) : Prop where
  malloc : MallocSpec rt Sr
  free : FreeSpec rt Sr
  alloc : RustAllocSpec rt Sr
  memcpy : MemcpySpec rt Sr
  weights : WeightsSpec rt Sr Sf
  tables : ProverAsm.Statement.TablesAt m0 S weightsTables
  aligned : ∀ t ∈ weightsAligned, (addrOf t.1).toNat % t.2 = 0
  out : WinUse S Sf σ T pool wp tb cell sc blocks m0 To outWinL LeanVM.Protocol.Verifier.outputWordWindows 36 1600
  room : Sr + 4504 ≤ S

/-- The ranges of the frame that the code writes from 5585 to 5697. -/
abbrev outL : List (Nat × Nat) := [(72, 80), (88, 96), (136, 144), (232, 240), (480, 504)]

end

public section

/-- Room on the stack for a call. Each proof names it, as `omega` is slow on a goal with a large number beside it. -/
theorem OutUse.deep [Host] {rt : Runtime} {S Sr Sf : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {m0 : MachineData} {To Ti : BitVec 64}
    (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) : Sr + 2888 + 112 ≤ S := Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) U.room

/-! ## Values -/

theorem by24_eval [Kraken.Labels] {E : Env} {v : Sym} {n : Nat} (h : v.eval E = BitVec.ofNat 64 n) : (by24 v).eval E = BitVec.ofNat 64 (24 * n) := by
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (v.eval E) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (v.eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h, mul_nat, mul_nat, add_nat]
  congr 1
  omega

/-- **The bytes of copied words.** -/
theorem copies_get [Kraken.Labels] {m0 : MachineData} {d' : DataMem} {E : Env} {a b : BitVec 64} (h1 : E.base 1 = a) (h2 : E.base 2 = b) :
    ∀ (n o o' : Nat), AllOf (fun w ↦ WordAt d' (place m0 E w) 8 (w.v.eval E).toNat) (copies o o' n) → (∀ i < 8 * n, (E.mem0.get? (b + BitVec.ofNat 64 (o' + i))).isSome) →
      ∀ i < 8 * n, d'.get? (a + BitVec.ofNat 64 (o + i)) = E.mem0.get? (b + BitVec.ofNat 64 (o' + i))
  | 0, _, _, _, _, i, hi => by omega
  | n + 1, o, o', h, hm, i, hi => by
    obtain ⟨hw, ht⟩ := h
    by_cases h8 : i < 8
    · have src : WordAt E.mem0 (E.base 2 + BitVec.ofNat 64 o') 8 (wordOf E.mem0 (E.base 2 + BitVec.ofNat 64 o') 8) := ⟨fun j hj ↦ by
        rw [h2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm j (by omega), rfl⟩
      have e : (Sym.load 2 o' 8).eval E = BitVec.ofNat 64 (wordOf E.mem0 (E.base 2 + BitVec.ofNat 64 o') 8) := ProverAsm.Bus.X64.Products.Tramp.load_of_wordAt h2 (by
        rw [← h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ _) (by decide))]; exact src)
      have hw : WordAt d' (E.base 1 + BitVec.ofNat 64 o) 8 ((Sym.load 2 o' 8).eval E).toNat := hw
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wordOf_lt_pow _ _ _) (by decide))] at hw
      have e1 := hw.byte h8
      have e2 := src.byte h8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h1, h2] at e1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h2] at e2
      exact e1.trans e2.symm
    · have := copies_get h1 h2 n (o + 8) (o' + 8) ht (fun j hj ↦ by rw [Nat.add_assoc]; exact hm (8 + j) (by omega)) (i - 8) (by omega)
      rwa [show o + 8 + (i - 8) = o + i by omega, show o' + 8 + (i - 8) = o' + i by omega] at this

/-- Scalars whose bytes are copied. -/
theorem esAt_moved {d d' : DataMem} {a b : BitVec 64} {xs : List E} (h : EsAt d b xs) (hw : NoWrap a (24 * xs.length)) (hs : ∀ i < 24 * xs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : EsAt d' a xs :=
  ⟨hw, fun i hi ↦ (hs i (by rwa [ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes] at hi)).trans (h.2 i hi)⟩

/-- The first of them. -/
theorem esAt_take {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) (n : Nat) : EsAt d a (xs.take n) := by
  have hl : (xs.take n).length ≤ xs.length := by rw [List.length_take]; omega
  refine ⟨Nat.le_trans (by omega) h.1, fun i hi ↦ ?_⟩
  have e : xs.flatMap E.toBytes = (xs.take n).flatMap E.toBytes ++ (xs.drop n).flatMap E.toBytes := by rw [← List.flatMap_append, List.take_append_drop]
  have hi' : i < (xs.flatMap E.toBytes).length := by rw [e, List.length_append]; omega
  rw [h.2 i hi']
  congr 1
  simp only [e]
  exact List.getElem_append_left hi

theorem esAt_same {d d' : DataMem} {own : List (BitVec 64 × Nat)} (hs : OwnSame own d d') {b : BitVec 64 × Nat} (hb : b ∈ own) {xs : List E} (hn : 24 * xs.length ≤ b.2) (h : EsAt d b.1 xs) : EsAt d' b.1 xs :=
  esAt_moved h h.1 fun _ hi ↦ hs b hb _ (inRange_lt' (Nat.lt_of_lt_of_le hi hn))

set_option maxRecDepth 20000 in
/-- **A refused `__rust_alloc`**, the code then at `raw_vec::handle_error` with a layout. -/
theorem refused_rust [Host] {k i : Nat} {s0 st : MachineState} (hi : (i, some rustAllocL) ∈ lateCalls) (hpc : st.pc = Kraken.label! handleL) (hdi : reg st.data .rdi = 8)
    (ha : AnsweredVia s0 rustAllocL (Host.addrOf (k + (i + 1))) (· = 0) (fun _ _ ↦ True) st) : Refused k s0 st := by
  refine .lib (c := ⟨rustAllocL, Host.addrOf (k + (i + 1)), (· = 0), RefusedExit, fun _ _ ↦ True⟩) ?_ (.inl ⟨hpc, by rw [hdi]; decide⟩) ha
  show _ ∈ allocsOf peCode k 5290 6326
  unfold allocsOf sitesOf
  unfold lateCalls at hi
  refine List.mem_filterMap.mpr ⟨(i, rustAllocL), List.mem_map.mpr ⟨_, hi, rfl⟩, ?_⟩
  have e : allocOf.lookup rustAllocL = some (rustAllocL, (· = 0)) := by simp [allocOf, rustAllocL, List.lookup_cons]
  simp only [e, Option.map_some]

theorem rust_calls : (5610, some rustAllocL) ∈ lateCalls := by decide +kernel
theorem weights_sub : weightsL ∈ lateSubs := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ws : List (BitVec 64 × Nat)} {k i : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {t0 buf vals pp To Ti : BitVec 64} {point xs : List E}

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti)
include H hpl U

/-- **The point's copy.** -/
theorem out_point {zt : Nat} (hzt : 288 ≤ zt) (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5585 ws ws σ' st) (hr : reg st.data .rbx = t0) (ht : (t0, zt) ∈ ws) (w1 : WordAt st.data.dmem (fr m0 1352) 8 buf.toNat) (w2 : WordAt st.data.dmem (fr m0 1360) 8 128)
    (p1 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 248) 8 pp.toNat) (p2 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 256) 8 point.length) (p3 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 272) 8 vals.toNat) (p4 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 280) 8 137)
    (hp : EsAt st.data.dmem pp point) (hh : Held ws pp (24 * point.length)) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' q, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5622 (bufBlock q (24 * point.length) ++ ws) ws σ'' st' → reg st'.data .r15 = buf → reg st'.data .r12 = vals → reg st'.data .rbp = BitVec.ofNat 64 point.length →
      WordAt st'.data.dmem (fr m0 136) 8 q.toNat → EsAt st'.data.dmem q point → q ≠ 0 ∧ q.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨n, hn⟩ : ∃ n, point.length = n := ⟨_, rfl⟩
  have hwp : pp.toNat + 24 * n ≤ 2 ^ 64 := hn ▸ hp.1
  have hlt : n < 2 ^ 64 := by omega
  have en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hn] at cont hh p2
  refine go H hpl h.kept okPt [t0, 0, buf, pp, BitVec.ofNat 64 n, vals] 0 rfl rfl h.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; have e := (own_seen H h.kept ht).part (o := 0) (k := 288) (show 0 + 288 ≤ zt by omega) (by decide); rw [BitVec.add_zero] at e; exact e) (List.pairwise_singleton _ _) (.inl rfl) h.reach ⟨reg_base hr rfl, trivial⟩
    ⟨w1, w2, p1, ?_, p3, p4, trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 n).toNat
    rw [en]
    exact p2
  · have h0 : n = 0 := by
      have : BitVec.ofNat 64 n = 0 := (isZ_iff G1.conds.1).mp rfl
      rw [← en, this]; rfl
    subst h0
    have h1 := h.leaf H (fun _ h ↦ h) G1 K1 rfl rfl
    obtain ⟨r1, r2, r3, -⟩ := G1.regs
    refine cont s1 σ' 8 h1 r1 r2 r3 G1.words.1 ?_ ⟨by decide, by decide⟩
    rw [List.length_eq_zero_iff.mp hn]
    exact ⟨show (8 : BitVec 64).toNat + 24 * 0 ≤ 2 ^ 64 by decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have h0 : n ≠ 0 := fun e ↦ absurd ((isZ_iff G1.conds.1).mpr (show BitVec.ofNat 64 n = 0 by rw [e]; rfl)) (by decide)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, -⟩ := G1.regs
  replace r1 : reg s1.data .r15 = buf := r1
  replace r2 : reg s1.data .r12 = vals := r2
  replace r3 : reg s1.data .rbp = BitVec.ofNat 64 n := r3
  replace r4 : reg s1.data .r14 = pp := r4
  have eb : (by24 (.var 22)).eval (cPt.envAt k (ghosts m0 [t0, 0, buf, pp, BitVec.ofNat 64 n, vals]) st.data) = BitVec.ofNat 64 (24 * n) := by24_eval rfl
  have r5' : reg s1.data .rbx = BitVec.ofNat 64 (24 * n) := r5.trans eb
  have f1 := frSame_add h.frame G1.frame (by rfl)
  have o1 := same_leaf H h (fun _ h ↦ h) G1 rfl
  refine rust_alloc_step H U.alloc U.deep K1 G1.pc.1 (n := 24 * n) (by rw [r6]; exact (congrArg BitVec.toNat eb).trans (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])) r7 (by omega) G1.reach fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have pc2 : s2.pc = Host.addrOf (k + 5611) := A2.pc.trans G1.pc.2
  have f2 := frSame_add f1 A2.frame rfl
  have o2 := o1.trans A2.blocks
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hre : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 okPtN [reg s2.data .rax, 0, buf, pp, BitVec.ofNat 64 n, vals, BitVec.ofNat 64 (24 * n)] 0 rfl rfl pc2 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre
    ⟨(A2.regs .r15 rfl).trans r1, (A2.regs .r12 rfl).trans r2, (A2.regs .rbp rfl).trans r3, rfl, (A2.regs .r14 rfl).trans r4, (A2.regs .rbx rfl).trans r5', trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
  by_cases hz : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · exact .done _ (stop s3 (refused_rust rust_calls G3.pc.1 G3.regs.1 (G1.pc.2 ▸ A2.answered (· = 0) hz s3 G3.reach)))
    · exact absurd ((isZ_iff G3.conds.1).mpr hz) (by decide)
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz, fun s2' G2 K2' ↦ ?_, trivial⟩
  obtain ⟨-, h8, rfl⟩ := hown.resolve_left fun hx ↦ hz hx.1
  set q := reg s2.data .rax with hq
  have sub : ∀ c ∈ ws, c ∈ (q, 24 * n) :: ws := fun _ h ↦ List.mem_cons_of_mem _ h
  have h2 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5611 ((q, 24 * n) :: ws) ws σ2 s2 := ⟨pc2, K2, f2, o2, A2.reach⟩
  have h2' := h2.leaf H sub G2 K2' rfl rfl
  obtain ⟨hs, ha⟩ := got_only H K2' sym_memcpy
  obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ : reg s2'.data .r15 = buf ∧ reg s2'.data .r12 = vals ∧ reg s2'.data .rbp = BitVec.ofNat 64 n ∧ reg s2'.data .rax = q ∧ reg s2'.data .r14 = pp ∧ reg s2'.data .rbx = BitVec.ofNat 64 (24 * n) ∧ True := G2.regs
  refine go H hpl K2' okPtM [q, 0, buf, pp, BitVec.ofNat 64 n, vals, BitVec.ofNat 64 (24 * n), gotAddr "memcpy"] 0 rfl rfl h2'.pc hs ha (.inl rfl) h2'.reach ⟨i1, i2, i3, i4, i5, i6, trivial⟩ ⟨got_word K2' sym_memcpy, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  have f3 := frSame_add h2'.frame G3.frame (by rfl)
  have o3 := same_leaf H h2' sub G3 rfl
  obtain ⟨b', hb', e1, hle⟩ := hh.resolve_left (by omega)
  have hnq := (List.nodup_cons.mp (own_nodup K2)).1
  obtain ⟨j1, j2, j3, j4, j5, j6, -⟩ : reg s3.data .r15 = buf ∧ reg s3.data .r12 = vals ∧ reg s3.data .rbp = BitVec.ofNat 64 n ∧ reg s3.data .rdi = q ∧ reg s3.data .rsi = pp ∧ reg s3.data .rdx = BitVec.ofNat 64 (24 * n) ∧ True := G3.regs
  refine copy_step H U.memcpy U.deep K3 G3.pc.1 G3.reach (b := (q, 24 * n)) (b' := b') List.mem_cons_self (List.mem_cons_of_mem _ hb') (fun e ↦ hnq (e ▸ hb')) (o := 0) (n := 24 * n) (by omega) (by simp) hle
    (j4.trans (BitVec.add_zero _).symm) (j5.trans e1.symm) (by rw [j6]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) fun s4 K4 A4 hby hsame ↦ ?_
  have mb := (own_live K3 (List.mem_cons_of_mem _ hb')).1
  have hg := copied_get (fun i hi ↦ mb i (Nat.lt_of_lt_of_le hi hle)) hby
  have o4 : OwnSame ws d0 s4.data.dmem := o3.trans (A4.blocks.sub fun c hc ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hc, by simpa using fun e : c = (q, 24 * n) ↦ hnq (e ▸ hc)⟩)
  have h4 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5618 ((q, 24 * n) :: ws) ws σ2 s4 := ⟨A4.pc.trans G3.pc.2, K4, frSame_add f3 A4.frame rfl, o4, A4.reach⟩
  refine go H hpl K4 okPtJ [0, 0, buf, 0, BitVec.ofNat 64 n, vals] 0 rfl rfl h4.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h4.reach ⟨(A4.regs .r15 rfl).trans j1, (A4.regs .r12 rfl).trans j2, (A4.regs .rbp rfl).trans j3, trivial⟩
    trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s5 G5 K5 ↦ ?_, trivial⟩
  have h5 := h4.leaf H (fun _ h ↦ List.mem_cons_of_mem _ h) G5 K5 rfl rfl
  have hbb : bufBlock q (24 * n) = [(q, 24 * n)] := ite_eq_right (by omega)
  have f35 : FrSame m0 [] s3.data.dmem s5.data.dmem := frSame_add A4.frame G5.frame (by rfl)
  obtain ⟨t1, t2, t3, -⟩ := G5.regs
  refine cont s5 σ2 q (by rw [hbb]; exact h5) t1 t2 t3 (f35.word rfl (by omega) G3.words.1) ?_ ⟨hz, h8⟩
  have s45 : OwnSame ((q, 24 * n) :: ws) s4.data.dmem s5.data.dmem := same_leaf H h4.rebase (fun _ h ↦ h) G5 rfl
  have ws3 : OwnSame ws st.data.dmem s3.data.dmem := fun c hc x hx ↦ (o3 c hc x hx).trans (h.same c hc x hx).symm
  refine esAt_moved hp (by rw [hn]; exact (own_live K2 List.mem_cons_self).2.1) fun i hi ↦ ?_
  rw [hn] at hi
  have e4 := hg i hi
  rw [BitVec.add_zero] at e4
  refine (s45 _ List.mem_cons_self _ (inRange_lt' hi)).trans (e4.trans ?_)
  rw [e1] 
  exact ws3 b' hb' _ (e1 ▸ inRange_lt' (Nat.lt_of_lt_of_le hi hle))

/-- **The output words' weights**: `xs` is the table of the seven, of 128 elements. -/
theorem out_weights {np : Nat} (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5622 ws ws σ' st) (r1 : reg st.data .r15 = buf) (r2 : reg st.data .r12 = vals) (r3 : reg st.data .rbp = BitVec.ofNat 64 np)
    (hb : (buf, 3072) ∈ ws) (hx : EsAt st.data.dmem buf xs) (hl : xs.length = 128) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' w, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5697 ((w, 38400) :: ws) ws σ'' st' → reg st'.data .r15 = buf → reg st'.data .r12 = vals → reg st'.data .r14 = BitVec.ofNat 64 1600 →
      FrSame m0 [(72, 80), (88, 96), (232, 240), (480, 504)] st.data.dmem st'.data.dmem → WordAt st'.data.dmem (fr m0 72) 8 (BitVec.ofNat 64 np).toNat → WordAt st'.data.dmem (fr m0 88) 8 1600 → WordAt st'.data.dmem (fr m0 232) 8 w.toNat →
      EsAt st'.data.dmem w (weightsOf LeanVM.Protocol.Verifier.outputWordWindows (xs.take 36) 1600).toList → w ≠ 0 ∧ w.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hs, ha⟩ := got_only H h.kept malloc_sym
  refine go H hpl h.kept okW36 [gotAddr "malloc", 0, buf, 0, BitVec.ofNat 64 np, vals] 0 rfl rfl h.pc hs ha (.inl rfl) h.reach ⟨r1, r2, r3, trivial⟩ ⟨got_word h.kept malloc_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  have f1 := frSame_add h.frame G1.frame (by rfl)
  have o1 := same_leaf H h (fun _ h ↦ h) G1 rfl
  obtain ⟨g1, g2, g3, g4, -⟩ : reg s1.data .r15 = buf ∧ reg s1.data .r12 = vals ∧ reg s1.data .rbp = BitVec.ofNat 64 np ∧ reg s1.data .rdi = BitVec.ofNat 64 864 ∧ True := G1.regs
  refine malloc_step H U.malloc U.deep K1 G1.pc.1 (n := 864) (by rw [g4]; rfl) (by decide) G1.reach fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have pc2 : s2.pc = Host.addrOf (k + 5625) := A2.pc.trans G1.pc.2
  have f2 := frSame_add f1 A2.frame rfl
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hre : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 okW36N [reg s2.data .rax, 0, buf, 0, BitVec.ofNat 64 np, vals] 0 rfl rfl pc2 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre
    ⟨(A2.regs .r15 rfl).trans g1, (A2.regs .r12 rfl).trans g2, (A2.regs .rbp rfl).trans g3, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
  by_cases hz : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · exact .done _ (stop s3 (refused_malloc (i := 5624) (malloc_calls 5624 (by simp)) G3.pc.1 G3.regs.1 (G1.pc.2 ▸ A2.answered (· = 0) hz s3 G3.reach)))
    · exact absurd ((isZ_iff G3.conds.1).mpr hz) (by decide)
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz, fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨-, -, rfl⟩ := hown.resolve_left fun hx ↦ hz hx.1
  set w := reg s2.data .rax with hw
  have sub : ∀ c ∈ ws, c ∈ (w, 864) :: ws := fun _ h ↦ List.mem_cons_of_mem _ h
  have h2 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5625 ((w, 864) :: ws) ws σ2 s2 := ⟨pc2, K2, f2, o1.trans A2.blocks, A2.reach⟩
  have h3 := h2.leaf H sub G3 K3 rfl rfl
  obtain ⟨j1, j2, j3, -⟩ : reg s3.data .r15 = buf ∧ reg s3.data .r12 = vals ∧ reg s3.data .rax = w ∧ True := G3.regs
  have hnw := (List.nodup_cons.mp (own_nodup K3)).1
  have hmw : (w, 864) ∈ (w, 864) :: ws := List.mem_cons_self
  have hne : (w, 864) ≠ (buf, 3072) := fun e ↦ (show ¬ (864 : Nat) = 3072 by decide) (congrArg Prod.snd e)
  -- the copy
  refine go H hpl K3 okCopy [w, buf, 0, 0, 0, vals] 864 rfl rfl h3.pc (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_apart K3 hmw (sub _ hb) hne, List.pairwise_singleton _ _⟩)
    (.inr ⟨(w, 864), rfl, le_rfl, fun q hq ↦ ⟨_, hmw, hq⟩⟩) h3.reach ⟨reg_base j3 rfl, reg_base j1 rfl, j2, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s4 G4 K4 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact own_seen H K3 hmw
    · rw [List.mem_singleton.mp hr]; exact own_seen H K3 (sub _ hb)
  have f34 : FrSame m0 [] s3.data.dmem s4.data.dmem := FrSame.mono G4.frame rfl
  have o34 : OwnSame ws s3.data.dmem s4.data.dmem := fun c hc q hq ↦ G4.off q (K3.own_stk H (sub c hc) hq) fun p hp h1 b n hbn hin ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd h1 (by decide)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
    have hin : w.toNat + 0 ≤ q.toNat ∧ q.toNat < w.toNat + 864 := hin
    have : InRange w 864 q := (inRange_iff (own_live K3 hmw).2.1).mpr ⟨by show w.toNat ≤ _; omega, hin.2⟩
    exact hnw (own_eq K3 hmw (sub c hc) this hq ▸ hc)
  have hs3 : OwnSame ws st.data.dmem s3.data.dmem := fun c hc q hq ↦ (h3.same c hc q hq).trans (h.same c hc q hq).symm
  have hx3 : EsAt s3.data.dmem buf xs := esAt_same hs3 hb (by rw [hl]) hx
  have hl36 : (xs.take 36).length = 36 := by rw [List.length_take]; omega
  have cp : EsAt s4.data.dmem w (xs.take 36) := by
    have hm := (own_live K3 (sub _ hb)).1
    have := copies_get (m0 := m0) (a := w) (b := buf) (d' := s4.data.dmem) (E := cCopy.envAt k (ghosts m0 [w, buf, 0, 0, 0, vals]) s3.data) rfl rfl 108 0 0 G4.words fun i hi ↦ by rw [Nat.zero_add]; exact hm i (by simp only; omega)
    refine esAt_moved (esAt_take hx3 36) (by rw [hl36]; exact (own_live K3 hmw).2.1) fun i hi ↦ ?_
    rw [hl36] at hi
    have := this i (by omega)
    rwa [Nat.zero_add] at this
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := G4.regs
  replace q1 : reg s4.data .r15 = buf := q1.trans (ptr0_eval _ _)
  replace q2 : reg s4.data .r12 = vals := q2
  replace q3 : reg s4.data .rbx = w := q3.trans (ptr0_eval _ _)
  have V := U.out
  refine weights_step H U.weights U.deep K4 G4.pc.1 G4.reach (fun s5 hr5 ha5 ↦ stop s5 (refused_sub weights_sub G4.reach G4.pc.1 hr5 ha5)) V.fn (by decide) V.ro V.got U.tables U.aligned V.table (words := xs.take 36) hmw hl36 (show 24 * 36 ≤ 864 by decide) cp (by rw [hl36]; exact V.fit) (by decide)
    (q4.trans (frame_ptr H (rs := [(w, 864), (buf, 3072)]) rfl 480)) q5 (q6.trans (ptr0_eval _ _)) q7 q8 fun s5 σ5 p K5 A5 z0 z1 z2 hE hp0 hp8 ↦ ?_
  have pc5 : s5.pc = Host.addrOf (k + 5690) := A5.pc.trans G4.pc.2
  have sub5 : ∀ c ∈ ws, c ∈ (p, 24 * 1600) :: (w, 864) :: ws := fun c h ↦ List.mem_cons_of_mem _ (sub c h)
  have K5' : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ5 lines' ((w, 864) :: (p, 38400) :: ws) s5.data := K5.perm (List.Perm.swap _ _ _)
  have h5 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 outL d0 5690 ((w, 864) :: (p, 38400) :: ws) ws σ5 s5 :=
    ⟨pc5, K5', frSame_add (frSame_add h3.frame f34 rfl) A5.frame rfl, (h3.same.trans o34).trans (A5.blocks.sub sub), A5.reach⟩
  obtain ⟨hs, ha⟩ := got_only H K5' free_sym
  refine go H hpl K5' okOutW [gotAddr "free", 0, buf, 0, 0, vals, w, BitVec.ofNat 64 1600, p, BitVec.ofNat 64 1600] 0 rfl rfl pc5 hs ha (.inl rfl) A5.reach
    ⟨(A5.regs .r15 rfl).trans q1, (A5.regs .r12 rfl).trans q2, (A5.regs .rbx rfl).trans q3, trivial⟩ ⟨z0, z1, z2, got_word K5' free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, trivial⟩
  obtain ⟨y1, y2, y3, y4, -⟩ := G6.regs
  have hr5 := h5.rebase
  refine Here.free H U.free U.deep (kp' := (p, 38400) :: ws) (L := [(88, 96), (232, 240)]) (d0 := s5.data.dmem) (kp := (w, 864) :: (p, 38400) :: ws) ⟨h5.pc, h5.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h5.reach⟩ (fun _ h ↦ h) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩)
    G6 K6 rfl rfl y4 fun s7 σ7 h7 rr ww ↦ ?_
  have g0 : FrSame m0 [(72, 80), (88, 96), (232, 240), (480, 504)] st.data.dmem s3.data.dmem := frSame_add (frSame_add (FrSame.mono (L' := [(72, 80), (88, 96), (232, 240), (480, 504)]) G1.frame rfl) A2.frame rfl) G3.frame (by rfl)
  have g7 := frSame_add (frSame_add (frSame_add g0 f34 rfl) A5.frame rfl) h7.frame rfl
  have w72 : WordAt s7.data.dmem (fr m0 72) 8 (BitVec.ofNat 64 np).toNat := (frSame_add (L := [(88, 96), (232, 240), (480, 504)]) (frSame_add (f34.mono rfl) A5.frame rfl) h7.frame rfl).word rfl (by omega) G3.words.1
  refine cont s7 σ7 p ⟨h7.pc, h7.kept, frSame_add h5.frame h7.frame rfl, h5.same.trans (h7.same.sub fun c hc ↦ List.mem_cons_of_mem _ hc), h7.reach⟩ ((rr .r15 rfl).trans y1) ((rr .r12 rfl).trans y2) ((rr .r14 rfl).trans y3) g7 w72
    (ww 88 _ (by omega) G6.words.1) (ww 232 _ (by omega) G6.words.2.1) ?_ ⟨hp0, hp8⟩
  exact esAt_same h7.same (b := (p, 38400)) List.mem_cons_self (by rw [Array.length_toList]; exact Nat.le_of_eq (congrArg (24 * ·) ProverAsm.Verifier.X64.accW_size)) hE

end

#guard_axioms out_point
#guard_axioms out_weights

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
