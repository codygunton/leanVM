module

public import ProverAsm.Bus.X64.Products.RL.CD.StepsC
public import ProverAsm.Bus.X64.Products.RL.CD.WalksD

/-!
# `gkr::prove_products_with`: `RL`'s part d, its steps

Part d's facts (`xdAt`): part e's blocks (`eBlocks`, as `XE`) and the chunks' block where the cut
has one (`dChunk`: at `chA`, `chB`, `chL` the block at ghost 1320 of capacity 1327, at `chN` the
grown one at 1328 of capacity 1329, at `chG` the one `__rust_realloc` left), each capacity's bytes
`cap << 4` (`chunkB`). From part d's entry `d0` (`d0_next`): no tree with groups, to tree 0's
`coarsen` (`cc0`), else the chunks' `__rust_alloc` (`rl_rustAlloc`, its size from `dCallOk`'s
`allocSz`: no overflow, `ovfS`), to `chA k`.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith
open ProverAsm.Bus.X64.Products.RL.E (eBlocks XE glKeep glOk_at lookup_none_of_all xe_carry eBlocks_carry
  caps_carry)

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
  | 7500 | 7502 | 7526 => chunkB (g 1327) (g 1320)
  | 7597 => if g 1328 = 0 then chunkB (g 1327) (g 1320) else chunkB (g 1329) (g 1328)
  | 7509 => chunkB (g 1329) (g 1328)
  | _ => []

/-- **Part d's facts at its cut `i`**: it holds (`Owns`) part e's blocks (`eBlocks`, each tree's groups'
capacity `cap t` no less than its halved count) and the chunks' (`dChunk`). -/
def xdAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
    Owns bk T sc (eBlocks g cap ++ dChunk i g) σ d.dmem

theorem xdAt_of_XE {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : XE T sc bk σ g d) (hi : dChunk i g = []) :
    xdAt T sc bk i σ g d := by
  obtain ⟨cap, hc, ho⟩ := h
  exact ⟨cap, hc, by rw [hi, List.append_nil]; exact ho⟩

/-- Part d's facts hold part e's (`XE`). -/
theorem XE_of_xdAt {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : xdAt T sc bk i σ g d) : XE T sc bk σ g d := by
  obtain ⟨cap, hc, ho⟩ := h
  exact ⟨cap, hc, ho.sub (List.sublist_append_left _ _)⟩

/-- The parts of `dCallOk` at a call of its walk returning to `C` whose check the leaf passes. -/
theorem dCallOk_leaf {A : Cut2} {Cs : List Cut2} {callee : Cut2 → Callee} {lb : Label}
    {regs : List (Reg64 × Sym)} {sz : Leaf → List (Nat × Sym) → Bool} {lv : List Leaf}
    (h : dCallOk A Cs callee lb regs sz (some lv) = true) {l : Leaf} (hl : l ∈ lv) {lb' : Label} {C : Cut2}
    (hC : C ∈ Cs) (hs : l.stop = .call lb' C.i) (he : callE (callee C) A C l.S = true) :
    let ex := exOf (callee C).res (callee C).resM
    let σ := σOf ex A C l.S
    lb' = lb ∧ KeepsBase σ = true ∧ ex.all keyOk = true ∧ 26 ≤ pOf σ ex A C ∧
      (∀ j, rlKeep j = true → σ.lookup j = none) ∧ (∀ j, glKeep j = true → σ.lookup j = none) ∧
      (∀ j, rlKeep j = true → ex.contains j = false) ∧ (∀ j, glKeep j = true → ex.contains j = false) ∧
      (∀ q ∈ limOf l.S ++ (callee C).clim, StackLim q = true) ∧ l.S.reg .rsp = some (.ptr 8 (-8)) ∧
      (∀ q ∈ regs, l.S.reg q.1 = some q.2) ∧ sz l σ = true := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h1 := List.all_eq_true.mp h0 C hC
  simp only [bne_self_eq_false, he, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h1
  have hall : ∀ (p : Nat → Bool), (∀ q : Nat × Sym, (!rlKeep q.1 && !glKeep q.1) = true → !p q.1 = true) →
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
    fun j hj => lookup_none_of_all (hall glKeep fun q hq => by
      simp only [Bool.and_eq_true] at hq; exact hq.2) hj,
    hex rlKeep h6, hex glKeep h7, List.all_eq_true.mp h8, beq_iff_eq.mp h9,
    fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h10 q hq), h11⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At one of the cuts `Bs` of part d with its facts (`xdAt`), or at a stop. -/
abbrev XNextD (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (Bs : List Cut2) (s : MachineState) : Prop :=
  (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨
    AtStop s

/-- **From part d's entry `d0`** with part e's blocks (`XE`, part c's `xcAt_d0`): tree 0's
`coarsen` (`cc0`) when no tree has groups, else the chunks' `__rust_alloc` of `capS n << 4` bytes
(`rl_rustAlloc`), at `chA k` (the first tree `k - 1` with groups) holding its block on success. -/
theorem d0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hal : RustAllocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) d0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XE T sc (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [cc0, chA 1, chA 2, chA 3]) st := by
  cases hw : run code jumpTargets stopsCD d0.i d0.S with
  | none => have h := okd0; rw [hw] at h; cases h
  | some lv =>
  have hok := okd0
  have hgl := gld0
  have hdc := dcd0
  rw [hw] at hok hgl hdc
  refine rl_walkR hp hpre hS d0_plain (fun B hB => by rw [List.mem_singleton.mp hB]; exact cc0_plain) hA hw hok cdPanics_sites
    (X' := fun B => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun _ hlf B hB hst _ σr d' _ hg _ hcl hx => ?_) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, by rw [List.mem_singleton.mp hB]; simp, g', h⟩)) ?_
    (fun _ _ _ hn => absurd hn List.not_mem_nil)
  · obtain rfl := List.mem_singleton.mp hB
    exact xdAt_of_XE (xe_carry hg (fun j hj => gOf_keep (glOk_at hgl hlf hB hst hj)) hcl (fun _ h => h) hx) rfl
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
  obtain ⟨cap, hcp, ho⟩ := hx
  have hg : ∀ j, rlKeep j = true → gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkr j hj) (hexr j hj)
  have hg' : ∀ j, glKeep j = true → gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkg j hj) (hexg j hj)
  have hchunk : dChunk C.i (gC (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) [(.rax, 1320)] []
      (d0.envAt k g st.data) st2.data) =
      chunkB ((sv (σOf (exOf [(.rax, 1320)] []) d0 C lf.S) 1327).eval (d0.envAt k g st.data)) (reg st2.data .rax) := by
    rw [hCi.1]; rfl
  refine ⟨cap, caps_carry hg' hcp, ?_⟩
  rw [eBlocks_carry hg hg', hchunk]
  rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
  · simp only [chunkB, h0, ↓reduceIte, List.append_nil]
    exact ho.keep hc fun b hb => by rw [hlv]; exact hb
  · simp only [chunkB, h0, ↓reduceIte]
    rw [← hrdi']
    exact (ho.alloc hn0 hblk hc hlv hla fun _ hb _ => hb).perm (List.perm_append_singleton _ _).symm

end

end

end ProverAsm.Bus.X64.Products.RL.CD
