module

public import ProverAsm.Bus.X64.Products.RL.CD.StepsC
public import ProverAsm.Bus.X64.Products.RL.CD.WalksD

/-!
# `gkr::prove_products_with`: `RL`'s part d, its steps

Part d's facts (`xdAt`): part e's blocks (`eBlocks`, as `XE`) and the chunks' block where the cut
has one (`dChunk`: at `chA`, `chB`, `chL`, `chW` the block at ghost 1320 of capacity 1327, at `chG`
and `chN` the grown one at 1328 of capacity 1329, none when `__rust_realloc` failed), each
capacity's bytes `cap << 4` (`chunkB`), and the chunks' loop's bounds (`chInv`: the capacity from
`4` to `2^60 - 1`, the length within it, the slot's offset `16 len + 8`, the slot's window). From
part d's entry `d0` (`d0_next`): no tree with groups, to tree 0's `coarsen` (`cc0`), else the
chunks' `__rust_alloc` (`rl_rustAlloc`, its size from `dCallOk`'s `allocSz`: no overflow, `ovfS`),
to `chA k`.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith
open ProverAsm.Bus.X64.Products.RL.E (eBlocks XE glKeep glOk_at lookup_none_of_all xe_carry eBlocks_carry
  caps_carry vrB treeE vblk_ne)
open ProverAsm.Contract.Bus.Balance (CoarsenSpec coarsenLabel)

set_option Elab.async false

@[expose] public section

/-! ## The chunks' sizes -/

theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

section
variable [Kraken.Labels]

/-- The overflow branch not taken: the count is at most `2^60 - 1`. -/
theorem ovfS_eval {env : Env} {n : Sym} (h : (ovfS n).eval env = false) :
    (n.eval env).toNat ≤ 1152921504606846975 := by
  simp only [ovfS, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits] at h
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), setWidth_replaceLow, setWidth_replaceLow] at h
  simp only [BitVec.setWidth_eq] at h
  refine Classical.byContradiction fun hx => ?_
  have hc : ((!(Sym.eval env n).ult 1152921504606846975#64) &&
      !(Sym.eval env n == 1152921504606846975#64)) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨by rw [BitVec.toNat_ofNat]; omega, fun he => hx (by rw [he]; decide)⟩
  rw [hc] at h
  simp only [ite_true] at h
  split at h <;> revert h <;> decide

/-- A capacity `capS n` of a count at most `2^60 - 1`: from `4` to `2^60 - 1`. -/
theorem capS_eval {env : Env} {n : Sym} (h : (n.eval env).toNat ≤ 1152921504606846975) :
    4 ≤ ((capS n).eval env).toNat ∧ ((capS n).eval env).toNat ≤ 1152921504606846975 := by
  simp only [capS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult]
  split
  · rename_i hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc
    exact ⟨by omega, h⟩
  · exact ⟨by decide, by decide⟩

/-- `c << 4`. -/
theorem shl4_eval {env : Env} {c : Sym} : (Sym.bin .shl .W64 c (.lit 4)).eval env = c.eval env <<< 4 := by
  simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide]

omit [Kraken.Labels] in
/-- `c << 4` of `c` below `2^60`: `16 c`. -/
theorem shl4_toNat {c : BitVec 64} (h : c.toNat ≤ 1152921504606846975) : (c <<< 4).toNat = 16 * c.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

end

/-! ## Part d's facts -/

/-- The chunks' block at `ptr` of capacity `cap`, `cap << 4` bytes: none when `ptr` is `0`. -/
def chunkB (cap ptr : BitVec 64) : List (BitVec 64 × Nat) := if ptr = 0 then [] else [(ptr, (cap <<< 4).toNat)]

/-- The chunks' block at part d's cut `i` (by directive). -/
def dChunk (i : Nat) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  match i with
  | 7500 | 7502 | 7526 | 7520 => chunkB (g 1327) (g 1320)
  | 7597 | 7509 => chunkB (g 1329) (g 1328)
  | _ => []

/-- The largest capacity of the chunks, `2^60 - 1`: its bytes `cap << 4` do not wrap. -/
abbrev capMax : Nat := 1152921504606846975

/-- **The chunks' loop's bounds at part d's cut `i`** (by directive): the capacity (1327, grown
1329) from `4` to `capMax`, the block (1320, grown 1328) not null; in the loop the length (1325)
within the capacity and the next slot's offset (1326) `16 len + 8`; the slot's window (1330) the
block's first slot (`chB`) or its slot `len` (`chW`). -/
def chInv (i : Nat) (g : Nat → BitVec 64) : Prop :=
  match i with
  | 7500 => 4 ≤ (g 1327).toNat ∧ (g 1327).toNat ≤ capMax
  | 7502 => g 1320 ≠ 0 ∧ 4 ≤ (g 1327).toNat ∧ (g 1327).toNat ≤ capMax ∧ g 1330 = g 1320
  | 7526 => g 1320 ≠ 0 ∧ 4 ≤ (g 1327).toNat ∧ (g 1327).toNat ≤ capMax ∧ (g 1325).toNat ≤ (g 1327).toNat ∧
      g 1326 = BitVec.ofNat 64 (16 * (g 1325).toNat + 8)
  | 7520 => g 1320 ≠ 0 ∧ 4 ≤ (g 1327).toNat ∧ (g 1327).toNat ≤ capMax ∧ (g 1325).toNat < (g 1327).toNat ∧
      g 1326 = BitVec.ofNat 64 (16 * (g 1325).toNat + 8) ∧ g 1330 = g 1320 + BitVec.ofNat 64 (16 * (g 1325).toNat)
  | 7597 => g 1328 ≠ 0 → 4 ≤ (g 1329).toNat ∧ (g 1329).toNat ≤ capMax ∧ (g 1325).toNat < (g 1329).toNat ∧
      g 1326 = BitVec.ofNat 64 (16 * (g 1325).toNat + 8)
  | 7509 => g 1328 ≠ 0 ∧ 4 ≤ (g 1329).toNat ∧ (g 1329).toNat ≤ capMax ∧ (g 1325).toNat < (g 1329).toNat ∧
      g 1326 = BitVec.ofNat 64 (16 * (g 1325).toNat + 8)
  | _ => True

/-- **Part d's facts at its cut `i`**: it holds (`Owns`) part e's blocks (`eBlocks`, each tree's groups'
capacity `cap t` no less than its halved count) and the chunks' (`dChunk`); the descriptors' runs
their states' (`DescRuns`) within their capacity (`RunsFit`); at tree 0's `coarsen` (`cc0`) its
runs (ghosts 1316, 1317) its descriptor's; the chunks' loop's bounds (`chInv`). -/
def xdAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
    Owns bk T sc (eBlocks g cap ++ dChunk i g) σ d.dmem) ∧
  DescRuns g ∧ RunsFit g ∧ (i = 7628 → g 1316 = g 1203 ∧ g 1317 = g 1204) ∧ chInv i g

/-- Part d's facts hold part e's (`XE`). -/
theorem XE_of_xdAt {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : xdAt T sc bk i σ g d) : XE T sc bk σ g d := by
  obtain ⟨⟨cap, hc, ho⟩, -⟩ := h
  exact ⟨cap, hc, ho.sub (List.sublist_append_left _ _)⟩

/-- A leaf of a walk `ccOk` checks at tree 0's `coarsen` gives its runs its descriptor's. -/
theorem ccOk_at [Host] {k : Nat} {A : Cut2} {lv : List Leaf} (h : ccOk A (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) (hs : l.stop = .at cc0.i) {g : Nat → BitVec 64} {d : MachineData} :
    gOf (σOf [] A cc0 l.S) (A.envAt k g d) 1316 = g 1203 ∧ gOf (σOf [] A cc0 l.S) (A.envAt k g d) 1317 = g 1204 := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, show cc0.i = 7628 from rfl, bne_self_eq_false, Bool.false_or, ccEq, Bool.and_eq_true,
    beq_iff_eq] at h'
  constructor
  · unfold gOf sv; rw [h'.1]; rfl
  · unfold gOf sv; rw [h'.2]; rfl

/-! ## The runs in memory -/

/-- A word of 8 bytes is below `2^64`. -/
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  have h : ∀ n, ((List.range n).map fun i => ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum <
      256 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_succ]
      have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
      generalize ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat = b at hb ⊢
      generalize 256 ^ n = P at ih ⊢
      have : b * P ≤ 255 * P := Nat.mul_le_mul_right _ (by omega)
      omega
  exact h 8

/-- **The runs at `a`**: `16 n` mapped bytes not wrapping hold `n` runs, whatever their words. -/
theorem runs_read {d : DataMem} {a : BitVec 64} {n : Nat}
    (hm : ∀ i < 16 * n, (d.get? (a + BitVec.ofNat 64 i)).isSome) (hnw : NoWrap a (16 * n)) :
    ∃ ones : List (Nat × Nat), ones.length = n ∧ RangesAt d a ones := by
  have hw : ∀ o, o + 8 ≤ 16 * n → UsizeAt d (off a o) (wordOf d (off a o) 8) := fun o ho =>
    usizeAt_of_wordAt ⟨fun j hj => by rw [off, addr_add]; exact hm _ (by omega), rfl⟩ (wordOf8_lt _ _)
  refine ⟨(List.range n).map fun j => (wordOf d (off a (16 * j)) 8, wordOf d (off a (16 * j + 8)) 8),
    by simp, by simpa using hnw, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact ⟨hw _ (by omega), hw _ (by omega)⟩

/-- The parts of `dCallOk` at a call of its walk returning to `C` whose check the leaf passes. -/
theorem dCallOk_leaf {A : Cut2} {Cs : List Cut2} {callee : Cut2 → Callee} {lb : Label}
    {regs : List (Reg64 × Sym)} {sz : Leaf → List (Nat × Sym) → Bool} {lv : List Leaf}
    (h : dCallOk A Cs callee lb regs sz (some lv) = true) {l : Leaf} (hl : l ∈ lv) {lb' : Label} {C : Cut2}
    (hC : C ∈ Cs) (hs : l.stop = .call lb' C.i) (he : callE (callee C) A C l.S = true) :
    let ex := exOf (callee C).res (callee C).resM
    let σ := σOf ex A C l.S
    lb' = lb ∧ KeepsBase σ = true ∧ ex.all keyOk = true ∧ 26 ≤ pOf σ ex A C ∧
      (∀ j, rlKeep j = true → σ.lookup j = none) ∧ (∀ j, cdKeep j = true → σ.lookup j = none) ∧
      (∀ j, rlKeep j = true → ex.contains j = false) ∧ (∀ j, cdKeep j = true → ex.contains j = false) ∧
      (∀ q ∈ limOf l.S ++ (callee C).clim, StackLim q = true) ∧ l.S.reg .rsp = some (.ptr 8 (-8)) ∧
      (∀ q ∈ regs, l.S.reg q.1 = some q.2) ∧ sz l σ = true := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h1 := List.all_eq_true.mp h0 C hC
  simp only [bne_self_eq_false, he, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h1
  have hall : ∀ (p : Nat → Bool), (∀ q : Nat × Sym, (!rlKeep q.1 && !cdKeep q.1) = true → !p q.1 = true) →
      (σOf (exOf (callee C).res (callee C).resM) A C l.S).all (fun q => !p q.1) = true := fun p hp =>
    List.all_eq_true.mpr fun q hq => hp q (List.all_eq_true.mp h5 q hq)
  have hex : ∀ (p : Nat → Bool), (!(exOf (callee C).res (callee C).resM).any p) = true → ∀ j, p j = true →
      (exOf (callee C).res (callee C).resM).contains j = false := fun p hp j hj =>
    Bool.eq_false_iff.mpr fun hc => by
      have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp hc, hj⟩
      rw [this] at hp
      cases hp
  refine ⟨beq_iff_eq.mp h1, h2, h3, of_decide_eq_true h4,
    fun j hj => lookup_none_of_all (hall rlKeep fun q hq => by
      simp only [Bool.and_eq_true] at hq; exact hq.1) hj,
    fun j hj => lookup_none_of_all (hall cdKeep fun q hq => by
      simp only [Bool.and_eq_true] at hq; exact hq.2) hj,
    hex rlKeep h6, hex cdKeep h7, List.all_eq_true.mp h8, beq_iff_eq.mp h9,
    fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h10 q hq), h11⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At one of the cuts `Bs` of part d with its facts (`xdAt`), or at a stop. -/
abbrev XNextD (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (Bs : List Cut2) (s : MachineState) : Prop :=
  (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨
    AtStop s

omit [Host] in
/-- Part d's facts at a cut with no chunks' block, from part e's (`XE`) and the runs'. -/
theorem xdAt_of_XE {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : XE T sc bk σ g d) (hi : dChunk i g = []) (hd : DescRuns g)
    (hr : RunsFit g) (hc : i = 7628 → g 1316 = g 1203 ∧ g 1317 = g 1204) (hch : chInv i g) :
    xdAt T sc bk i σ g d := by
  obtain ⟨cap, hcap, ho⟩ := h
  exact ⟨⟨cap, hcap, by rw [hi, List.append_nil]; exact ho⟩, hd, hr, hc, hch⟩

/-- **From part d's entry `d0`** with part c's facts (`xcAt`, part e's blocks by `xcAt_d0`): tree 0's
`coarsen` (`cc0`, its runs its descriptor's: `ccOk`) when no tree has groups, else the chunks'
`__rust_alloc` of `capS n << 4` bytes (`rl_rustAlloc`), at `chA k` (the first tree `k - 1` with
groups) holding its block on success. -/
theorem d0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hal : RustAllocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) d0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) d0.i) g d) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [cc0, chA 1, chA 2, chA 3]) st := by
  cases hw : run code jumpTargets stopsCD d0.i d0.S with
  | none => have h := okd0; rw [hw] at h; cases h
  | some lv =>
  have hok := okd0
  have hgl := gld0
  have hdc := dcd0
  have hcc := ccd0
  rw [hw] at hok hgl hdc hcc
  refine rl_walkR hp hpre hS d0_plain (fun B hB => by rw [List.mem_singleton.mp hB]; exact cc0_plain) hA hw hok cdPanics_sites
    (X' := fun B => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun lf hlf B hB hst _ σr d' _ hg _ hcl hx => ?_) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, by rw [List.mem_singleton.mp hB]; simp, g', h⟩)) ?_
    (fun _ _ _ hn => absurd hn List.not_mem_nil)
  · obtain rfl := List.mem_singleton.mp hB
    have hk : ∀ j, cdKeep j = true → gOf (σOf [] d0 cc0 lf.S) (d0.envAt k g st.data) j = g j :=
      fun j hj => gOf_keep (glOk_at hgl hlf hB hst hj)
    have h16 := ccOk_at hcc hlf hst (g := g) (d := st.data) (k := k)
    exact xdAt_of_XE (xe_carry hg (fun j hj => hk j (cdKeep_gl hj)) hcl (fun _ h => h) (xcAt_d0 hx)) rfl
      ((hx.2.2.2 (by decide)).carry hg fun j hj => hk j (cdKeep_d hj)) (RunsFit.carryR hx.2.2.1 hg)
      (fun _ => ⟨h16.1.trans (hk 1203 (by decide)).symm, h16.2.trans (hk 1204 (by decide)).symm⟩) trivial
  intro lf hlf lb C hC hs he st1 ⟨hm, hcd, hpc⟩
  rw [hs] at hpc
  have hCi : C.i = 7500 ∧ Plain C ∧ C ∈ [cc0, chA 1, chA 2, chA 3] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> exact ⟨rfl, chA_plain _, by simp⟩
  have hcal : cdCallee C = { res := [(.rax, 1320)] } := by unfold cdCallee; rw [hCi.1]; rfl
  obtain ⟨hlb, hkeys, hres, hp26, hkr, hkg, hexr, hexg, hlim, hrsp, hregs, hsz⟩ := dCallOk_leaf hdc hlf hC hs he
  rw [hcal] at hkeys hres hp26 hkr hkg hexr hexg hlim hsz he
  have hok' : callOk2 (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      d0 C (pOf (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) (exOf [(.rax, 1320)] []) d0 C) lf.S
      (limOf lf.S) [] [] = true := he
  /- the chunks' bytes: `capS n << 4`, no overflow -/
  simp only [allocSz, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hsz
  obtain ⟨⟨hcap, hov⟩, hrdi⟩ := hsz
  have hn := ovfS_eval (mem_of_allOf hcd hov)
  have hc4 := capS_eval hn
  rw [← hcap] at hc4
  have hrdi' : reg st1.data .rdi = (sv (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) 1327).eval (d0.envAt k g st.data) <<< 4 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, shl4_eval]
  have hn0 : 0 < (reg st1.data .rdi).toNat := by rw [hrdi', shl4_toNat hc4.2]; omega
  have hpw : PowTwo (reg st1.data .rsi).toNat :=
    ⟨3, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 8) (by simp))]; rfl⟩
  refine Eventually.mono (rl_rustAlloc hpre hS hSr hal d0_plain (by decide) hCi.2.1 hA hm hrsp hlb hpc hok'
    hp26 hkeys hres (fun j hj => hkr j (rlKeep_PRG hj)) (fun j hj => hexr j (rlKeep_PRG hj))
    (fun q hq => .inl (by simpa using hlim q (by simpa using hq))) hn0 hpw (X' := xdAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i)
    fun σ σ' st2 _ hx hc hout => ?_) fun s h => .inl ⟨C, hCi.2.2, _, h⟩
  obtain ⟨cap, hcp, ho⟩ := xcAt_d0 hx
  have hg : ∀ j, rlKeep j = true → gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkr j hj) (hexr j hj)
  have hgc : ∀ j, cdKeep j = true → gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkg j hj) (hexg j hj)
  have hg' : ∀ j, glKeep j = true → gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data j = g j := fun j hj => hgc j (cdKeep_gl hj)
  have hchunk : dChunk C.i (gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data) =
      chunkB ((sv (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) 1327).eval (d0.envAt k g st.data)) (reg st2.data .rax) := by
    rw [hCi.1]; rfl
  have h1327 : gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] [] (d0.envAt k g st.data) st2.data 1327 =
      (sv (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) 1327).eval (d0.envAt k g st.data) := gC_gOf rfl
  refine ⟨⟨cap, caps_carry hg' hcp, ?_⟩, (hx.2.2.2 (by decide)).carry hg (fun j hj => hgc j (cdKeep_d hj)),
    RunsFit.carryR hx.2.2.1 hg, fun h => absurd (hCi.1.symm.trans h) (by decide), ?_⟩
  swap
  · show chInv C.i _
    rw [hCi.1]
    show 4 ≤ (gC _ _ _ _ _ 1327).toNat ∧ (gC _ _ _ _ _ 1327).toNat ≤ capMax
    rw [h1327]
    exact hc4
  rw [eBlocks_carry hg hg', hchunk]
  rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
  · simp only [chunkB, h0, ↓reduceIte, List.append_nil]
    exact ho.keep hc fun b hb => by rw [hlv]; exact hb
  · simp only [chunkB, h0, ↓reduceIte]
    rw [← hrdi']
    exact (ho.alloc hn0 hblk hc hlv hla fun _ hb _ => hb).perm (List.perm_append_singleton _ _).symm

omit [Host] in
/-- Tree `t`'s runs' block among part e's: its state's runs' `Vec`, capacity not `0`. -/
theorem runs_mem {g : Nat → BitVec 64} {cap : Nat → Nat} {t : Nat} (ht : t < 3) (h0 : stG g t 3 ≠ 0) :
    (stG g t 4, 16 * (stG g t 3).toNat) ∈ eBlocks g cap := by
  have hv : (stG g t 4, 16 * (stG g t 3).toNat) ∈ vrB g t := by
    unfold vrB; rw [vblk_ne h0]; simp
  interval_cases t <;> simp [eBlocks, treeE, hv]

/-- **A `coarsen` of part d** (`rl_coarsen`): from `A`, its call (`dCallOk`: RDI the local area's
1344, RSI and RDX ghosts `ra`, `rl`, tree `t`'s runs' pointer and length by `A`'s facts, `hreg`) returning to
`C`, part d's facts carried (no chunks' block at either), or a stop. The runs are read off their
block (`runs_read`), part e's when there is one (`RunsFit`). -/
theorem co_call (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : CoarsenSpec rt Sr) {A C : Cut2} (hAp : Plain A)
    (hCp : Plain C) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) {t ra rl : Nat} (ht : t < 3)
    (hdA : ∀ g, dChunk A.i g = []) (hdC : ∀ g, dChunk C.i g = []) (hCi : C.i ≠ 7628) (hchC : ∀ g, chInv C.i g)
    (hcal : (cdCallee C).clim = [(8, 1344, 1368)]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    (hreg : ∀ σ d, xdAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i σ g d → g ra = stG g t 4 ∧ g rl = stG g t 5)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A [] [C] cdCallee [] cdPanics (some lv) = true)
    (hdc : dCallOk A [C] cdCallee coarsenLabel [(.rdi, .ptr 8 1344), (.rsi, .var ra), (.rdx, .var rl)]
      (fun _ _ => true) (some lv) = true) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [C]) st := by
  refine rl_walkR hp hpre hS hAp (fun _ h => absurd h List.not_mem_nil) hA hw hok cdPanics_sites
    (X' := fun _ _ _ _ => True) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ h => .inr h)
    (fun _ h => absurd h List.not_mem_nil) ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
  rintro lf hlf lb C' hC' hs he st1 ⟨hm, -, hpc⟩
  have hCC := List.mem_singleton.mp hC'
  subst C'
  rw [hs] at hpc
  obtain ⟨hlb, hkeys, hres, hp26, hkr, hkg, hexr, hexg, hlim, hrsp, hregs, -⟩ :=
    dCallOk_leaf hdc hlf (List.mem_singleton_self _) hs he
  rw [hcal] at hlim
  have he' : callOk2 (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res (cdCallee C).resM
      A C (pOf (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (exOf (cdCallee C).res (cdCallee C).resM) A C)
      lf.S (limOf lf.S) [(8, 1344, 1344 + 24)] [] = true := by
    rw [show (1344 + 24 : Nat) = 1368 from rfl, ← hcal]; exact he
  have hrsi : reg st1.data .rsi = g ra := hm.regs .rsi _ (hregs (.rsi, .var ra) (by simp))
  have hrdx : reg st1.data .rdx = g rl := hm.regs .rdx _ (hregs (.rdx, .var rl) (by simp))
  refine Eventually.mono (rl_coarsen hpre hS hSr hco hAp hAb hCp hA hm hrsp hlb hpc (o := 1344) (by decide) he'
    hp26 hkeys hres (fun j hj => hkr j (rlKeep_PRG hj)) (fun j hj => hexr j (rlKeep_PRG hj)) hlim
    (by rw [hregs (.rdi, .ptr 8 1344) (by simp)]; rfl) (fun σ hrt hx => ?_)
    (X' := xdAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) fun σ σ' st2 _ _ hx _ hc hkl _ => ?_)
    fun s h => h.imp_left fun h => ⟨C, List.mem_singleton_self _, _, h⟩
  · /- the runs: tree `t`'s state's, within its capacity, in its block when there is one -/
    obtain ⟨h4, h5⟩ := hreg σ st.data hx
    obtain ⟨⟨cap, -, ho⟩, -, hrf, -⟩ := hx
    rw [hrsi, h4]
    rw [h5] at hrdx
    have hle := hrf t ht
    by_cases h0 : (stG g t 5).toNat = 0
    · refine ⟨[], by rw [hrdx, h0]; rfl, ⟨by
          unfold NoWrap; have := (stG g t 4).isLt; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega,
        fun i hi => absurd hi (by simp)⟩, fun h => absurd rfl h⟩
    have hc0 : stG g t 3 ≠ 0 := fun h => by
      have : (stG g t 3).toNat = 0 := by rw [h]; rfl
      omega
    obtain ⟨hlv, hB⟩ := ho.live _ (List.mem_append_left _ (runs_mem ht hc0))
    have hbm := hrt.2.1.1.2.2 _ hlv
    obtain ⟨ones, hl, hr⟩ := runs_read (d := st1.data.dmem) (a := stG g t 4) (n := (stG g t 5).toNat)
      (fun i hi => hbm.1 i (by dsimp only; omega)) (by have := hbm.2.1; unfold NoWrap at this ⊢; dsimp only at this; omega)
    refine ⟨ones, by rw [hrdx, hl], hr, fun _ => ⟨_, hlv, hB, by dsimp only; omega, le_rfl, ?_⟩⟩
    dsimp only
    rw [hl]
    omega
  · obtain ⟨⟨cap, hcp, ho⟩, hds, hrf, -⟩ := hx
    have hg : ∀ j, rlKeep j = true → gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
        (cdCallee C).resM (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkr j hj) (hexr j hj)
    have hgc : ∀ j, cdKeep j = true → gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
        (cdCallee C).resM (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkg j hj) (hexg j hj)
    refine ⟨⟨cap, caps_carry (fun j hj => hgc j (cdKeep_gl hj)) hcp, ?_⟩,
      hds.carry hg (fun j hj => hgc j (cdKeep_d hj)), RunsFit.carryR hrf hg, fun h => absurd h hCi, hchC _⟩
    rw [eBlocks_carry hg (fun j hj => hgc j (cdKeep_gl hj)), hdC, List.append_nil]
    rw [hdA, List.append_nil] at ho
    exact ho.keep hc hkl

/-- **Tree 0's `coarsen`** (`cc0 → co0`): its runs (RSI, RDX ghosts 1316, 1317) its descriptor's. -/
theorem cc0_co0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : CoarsenSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) cc0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) cc0.i) g d) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [co0]) st :=
  co_call hp hpre hS hSr hco cc0_plain co0_plain (by decide) (t := 0) (by decide) (fun _ => rfl) (fun _ => rfl)
    (by decide) (fun _ => trivial) rfl hA (fun _ _ hx => by
      obtain ⟨-, hd, -, hc, -⟩ := hx
      exact ⟨(hc rfl).1.trans (hd 0 (by decide)).1, (hc rfl).2.trans (hd 0 (by decide)).2⟩)
    wcc0 (wcc0 ▸ okcc0) (wcc0 ▸ dccc0)

/-- **Tree 1's `coarsen`** (`co0 → co1`). -/
theorem co0_co1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : CoarsenSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) co0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) co0.i) g d) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [co1]) st :=
  co_call hp hpre hS hSr hco co0_plain co1_plain (by decide) (t := 1) (by decide) (fun _ => rfl) (fun _ => rfl)
    (by decide) (fun _ => trivial) rfl hA (fun _ _ hx => hx.2.1 1 (by decide)) wco0 (wco0 ▸ okco0) (wco0 ▸ dcco0)

/-- **Tree 2's `coarsen`** (`co1 → co2`). -/
theorem co1_co2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : CoarsenSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) co1
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) co1.i) g d) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [co2]) st :=
  co_call hp hpre hS hSr hco co1_plain co2_plain (by decide) (t := 2) (by decide) (fun _ => rfl) (fun _ => rfl)
    (by decide) (fun _ => trivial) rfl hA (fun _ _ hx => hx.2.1 2 (by decide)) wco1 (wco1 ▸ okco1) (wco1 ▸ dcco1)

/-- **To part e's entry** (`co2 → ve`, `ve` a `Plain` cut): part e's facts (`XE`, `XE_of_xdAt`), the
groups' ghosts kept (`glOk cdKeep`). -/
theorem co2_ve (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) co2
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) co2.i) g d) g st) :
    Eventually (step1 Host.exe) (fun s => (∃ B ∈ [ve], CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B
      (XE T sc (Blk σ0 m0 T pool wp cell sc a)) s) ∨ AtStop s) st :=
  rl_walkR hp hpre hS co2_plain (fun B hB => by rw [List.mem_singleton.mp hB]; exact ve_plain) hA wco2
    (wco2 ▸ okco2) cdPanics_sites (X' := fun _ => XE T sc (Blk σ0 m0 T pool wp cell sc a))
    (fun _ hlf _ hB hst _ _ _ _ hg _ hcl hx => xe_carry hg
      (fun j hj => gOf_keep (glOk_at (wco2 ▸ glco2) hlf hB hst (cdKeep_gl hj))) hcl (fun _ h => h) (XE_of_xdAt hx))
    (fun _ _ h => .inr h) (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', h⟩))
    (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.RL.CD
