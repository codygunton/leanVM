module

public import ProverAsm.Bus.X64.Products.BIN.Nodes
public import ProverAsm.Bus.X64.Products.BIN.PushWalks
public import ProverAsm.Bus.X64.Products.R.Reserve

/-!
# `gkr::prove_products_with`: the binary layer's six pushes

After the combiner the binary layer sends the six nodes (`afterLambda`): push `j` (`BIN.P j`) sends
`kidJ a j`, node `j % 2` of tree `j / 2`, whose limbs are ghosts `160 + 3 j` on (`BinL.lanes`), and
leaves `restJ a j`. Each push is `R`'s: from the count's load (`t2x`, or the last push's `pdC`) the
lane store (`to_ln`) or `duplex` first (`duplex_call`, then `dx_ln`); the lane store's push, directly
(`ln_hd`) or after `do_reserve_and_handle` (`ln_rv`, `rv_hd`); the push to the count's load
(`hd_pd`).

- `BinL`: the ghost facts through the pushes (`BinG`, `D` odd, the layer below's headers, ghost 155,
  the six nodes' limbs);
- `t2_t2x`: tree 2's nodes copied, the nodes' regions dropped;
- `count_lt`, `count_eq`: the count's branch (`cmpq $4`).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Bus.X64.LayoutTables (load_limb)
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexSym duplexStack duplexed)
open ProverAsm.Statement.Transcript (observed)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **The `j`th scalar the binary layer sends**: node `j % 2` of tree `j / 2`. -/
def kidJ (a : ProductsArgs) (j : Nat) : E := kid a ⟨j / 2 % 3, Nat.mod_lt _ (by decide)⟩ (j % 2)

/-- After the six nodes: the challenge, then the walk from `D - 1` at the point `[y]`. -/
def afterKids (a : ProductsArgs) : Script (List E × List E) :=
  .sample fun y => fromLayer a (a.D - 1) ⟨binVals a y, [y]⟩

/-- **What remains after the `j`th scalar**: the later ones sent, then `afterKids`. -/
def restJ (a : ProductsArgs) (j : Nat) : Script (List E × List E) :=
  ((List.range 6).drop (j + 1)).foldr (fun i k => .send (kidJ a i) k) (afterKids a)

theorem afterLambda_eq (a : ProductsArgs) : afterLambda a = .send (kidJ a 0) (restJ a 0) := rfl

theorem restJ_succ (a : ProductsArgs) {j : Nat} (hj : j < 5) :
    restJ a j = .send (kidJ a (j + 1)) (restJ a (j + 1)) := by
  interval_cases j <;> rfl

theorem restJ_five (a : ProductsArgs) : restJ a 5 = afterKids a := rfl

/-- **The pushes' ghost facts**: `BinG`, `D` odd, the layer below's headers, ghost 155 `D - 1`, and
each tree's nodes' limbs. -/
def BinL (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  BinG a g ∧ a.D % 2 = 1 ∧ HdrG a g ∧ (g 155).toNat = a.D - 1 ∧ ∀ u : Fin 3, KidLanes a u g

/-- They hold under ghosts that agree on theirs: below 178, but 144 to 147. -/
theorem BinL.congr {a : ProductsArgs} {g g' : Nat → BitVec 64}
    (k : ∀ j, (j < 144 ∨ 147 < j) → j < 178 → g' j = g j) (h : BinL a g) : BinL a g' := by
  obtain ⟨⟨h152, h150, h154⟩, hodd, hhdr, h155, hkl⟩ := h
  replace k : ∀ j, (j < 144 ∨ (147 < j ∧ j < 178)) → g' j = g j := fun j hj =>
    k j (hj.imp_right And.left) (by omega)
  refine ⟨⟨by rw [k 152 (by omega)]; exact h152, by rw [k 150 (by omega)]; exact h150,
    by rw [k 154 (by omega), k 152 (by omega)]; exact h154⟩, hodd, fun t => ?_,
    by rw [k 155 (by omega)]; exact h155, fun u => ?_⟩
  · have := t.isLt
    rw [k (129 + t.val) (by omega), k (121 + 3 * t.val) (by omega), k 154 (by omega)]
    exact hhdr t
  · have := u.isLt
    obtain ⟨h0, h1⟩ := hkl u
    exact ⟨fun j => by have := j.isLt; rw [k _ (by omega)]; exact h0 j,
      fun j => by have := j.isLt; rw [k _ (by omega)]; exact h1 j⟩

/-- A push keeps them (their ghosts are none of 144 to 147). -/
theorem binL_keep {a : ProductsArgs} : LKeep (BinL a) := fun _ _ k => BinL.congr fun j hj _ => k j hj

/-- The `j`th scalar's limbs: ghosts `160 + 3 j` on. -/
theorem BinL.lanes {a : ProductsArgs} {g : Nat → BitVec 64} (h : BinL a g) {j : Nat} (hj : j < 6) :
    XLanes (kidJ a j) (160 + 3 * j) g := by
  have hkl := h.2.2.2.2
  interval_cases j
  · exact (hkl 0).1
  · exact (hkl 0).2
  · exact (hkl 1).1
  · exact (hkl 1).2
  · exact (hkl 2).1
  · exact (hkl 2).2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- The count of the scalars waiting, at a cut whose own region 0 is the `ProverState`. -/
theorem count_load [Kraken.Labels] {A : Cut2} (hA0 : A.rs[own 0]? = some (3, 288))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge} {g : Nat → BitVec 64}
    {d : MachineData} (hfx : Fixed m0 48 g) (hpr : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d) :
    (A.envAt k g d).load (own 0) 232 8 = BitVec.ofNat 64 h.pending.length ∧ h.pending.length ≤ 4 := by
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  have hfs' : TranscriptTier.FsAt (A.envAt k g d).mem0 ((A.envAt k g d).base (own 0)) h := by
    rw [Env.base_eq (show (A.envAt k g d).regions[own 0]? = _ from regions_some hA0),
      show g 3 = reg m0 .rdx from hfx.regs .rdx]
    exact hfs
  exact ⟨ProverAsm.Transcript.X64Tier.load_count hfs', ProverAsm.Transcript.X64Tier.FsAt.count_le hfs⟩

/-- **The count's branch, fewer than four** (`cmpq $4; jne`). -/
theorem count_lt [Kraken.Labels] {A : Cut2} (hA0 : A.rs[own 0]? = some (3, 288))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge} {g : Nat → BitVec 64}
    {d : MachineData} (hfx : Fixed m0 48 g) (hpr : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d)
    (hcond : (SBool.cmp .eq .W64 (ldp 232) (.lit 4)).not.eval (A.envAt k g d) = true) : h.pending.length < 4 := by
  obtain ⟨hl, hle⟩ := count_load (k := k) hA0 hfx hpr
  simp only [ldp, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_true'] at hcond
  rw [hl] at hcond
  have hne : h.pending.length ≠ 4 := fun h4 => by rw [h4] at hcond; exact absurd hcond (by decide)
  omega

/-- **The count's branch, four** (`cmpq $4; jne` not taken): `duplex` first. -/
theorem count_eq [Kraken.Labels] {A : Cut2} (hA0 : A.rs[own 0]? = some (3, 288))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge} {g : Nat → BitVec 64}
    {d : MachineData} (hfx : Fixed m0 48 g) (hpr : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d)
    (hcond : (SBool.cmp .eq .W64 (ldp 232) (.lit 4)).not.eval (A.envAt k g d) = false) : h.pending.length = 4 := by
  obtain ⟨hl, hle⟩ := count_load (k := k) hA0 hfx hpr
  simp only [ldp, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_false', beq_iff_eq] at hcond
  rw [hl] at hcond
  have := congrArg BitVec.toNat hcond
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **`t2 → t2x`** (`t2One → t2x`): tree 2's nodes copied to the frame, their limbs ghosts 172 to 177
(the identity's literals when the level stores one); the nodes' regions dropped; `BinL`. -/
theorem t2_t2x (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S) (two : Bool)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.nodeC 2 two)
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes 2 two g d) g st)
    (hm : Match ((BIN.nodeC 2 two).envAt k g st.data) (if two then BIN.wkT2.S1 else BIN.wkT2One.S1) st'.data)
    (hpc : st'.pc = Host.addrOf (k + BIN.t2x.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.t2x
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a (afterLambda a) sp bytes sp g d ∧ BinL a g)
      (gOf (srcσ (if two then BIN.wkT2.S1 else BIN.wkT2One.S1) BIN.wT2σ) ((BIN.nodeC 2 two).envAt k g st.data)) st' := by
  have hB := nodeShape 2 two
  have hb := hA.p.1
  have hfx := hA.fixed
  obtain ⟨⟨hpr, hbg, hodd, hhdr⟩, ⟨hn0, hn1⟩, h155, hkl⟩ := hA.p.2
  let env := (BIN.nodeC 2 two).envAt k g st.data
  /- the edge's ghosts: the limbs, loads of the nodes' regions or the identity's -/
  obtain ⟨τ, hτ, hok, hL, hR, hkeys, hτk⟩ : ∃ τ : List (Nat × Sym),
      srcσ (if two then BIN.wkT2.S1 else BIN.wkT2One.S1) BIN.wT2σ = τ ∧
      edgeOk2 τ (BIN.nodeC 2 two) BIN.t2x 26 (if two then BIN.wkT2.S1 else BIN.wkT2One.S1) stk = true ∧
      (∀ j : Fin 3, sv τ (172 + j.val) = .load (own 4) (8 * j.val) 8) ∧
      (∀ j : Fin 3, sv τ (175 + j.val) =
        if two then .load (own 5) (8 * j.val) 8 else .lit (if j.val = 0 then 1 else 0)) ∧
      KeepsBase τ = true ∧ ∀ q ∈ τ, 172 ≤ q.1 ∧ q.1 ≤ 177 := by
    obtain ⟨ok1, ok2, e1, e2⟩ := BIN.okT2T2x
    cases two
    · exact ⟨_, e2, by rw [← e2]; exact ok2, fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl,
        by decide, by decide⟩
    · exact ⟨_, e1, by rw [← e1]; exact ok1, fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl,
        by decide, by decide⟩
  rw [hτ]
  have hout : ∀ j, j < 172 ∨ 177 < j → gOf τ env j = g j := fun j hj =>
    BL.gOf_out (fun q hq he => by have := hτk q hq; omega) env
  have hgg : ∀ j, BaseG j → gOf τ env j = g j := fun j hj => gOf_base hkeys hj
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR' : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hB.std hfx hb (by decide) h
  have hb' : Base m0 (gOf τ env) st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hout j (by
        rcases hj with rfl | rfl | ⟨u, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases u <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk hR'
  /- tree 2's limbs -/
  have hlanes : KidLanes a 2 (gOf τ env) := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show (sv τ (172 + j.val)).eval env = _
      rw [hL j]
      exact load_limb (Env.base_eq (regions_some hB.left)) hn0 j
    · show (sv τ (175 + j.val)).eval env = _
      rw [hR j]
      cases two with
      | true =>
        simp only [↓reduceIte] at hn1 ⊢
        exact load_limb (Env.base_eq (regions_some (hB.right rfl))) hn1 j
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hn1 ⊢
        rw [show kid a 2 1 = 1 from hn1, one_limb]
        rfl
  have hbinL : BinL a (gOf τ env) := by
    obtain ⟨h152, h150, h154⟩ := hbg
    refine ⟨⟨by rw [hout 152 (by omega)]; exact h152, by rw [hout 150 (by omega)]; exact h150,
      by rw [hout 154 (by omega), hout 152 (by omega)]; exact h154⟩, hodd, fun t => ?_,
      by rw [hout 155 (by omega)]; exact h155, fun u => ?_⟩
    · have := t.isLt
      rw [hout (129 + t.val) (by omega), hout (121 + 3 * t.val) (by omega), hout 154 (by omega)]
      exact hhdr t
    · rcases (show u.val < 2 ∨ u = 2 from (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u.isLt)).imp_right
        fun h => Fin.ext h) with hu | rfl
      · obtain ⟨h0, h1⟩ := hkl u hu
        exact ⟨fun j => by have := j.isLt; rw [hout _ (by omega)]; exact h0 j,
          fun j => by have := j.isLt; rw [hout _ (by omega)]; exact h1 j⟩
      · exact hlanes
  refine pstep hpre hS hB.std cut2_std hA hm hpc hok hkeys (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)) ⟨hpr', hbinL⟩
  -- the writes: the stack, `IN_TASK`'s byte
  simp only [hB.dirty, stk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inr fun x h => .inl (task_dirty (hB.task g) (cut3_task _) (by decide) (hout taskG (by decide)) h)
  · exact .inl rfl
  · exact .inl rfl

/-- **To a lane store from a count's load** (`t2x`, a push's `pdC`; or after `duplex`, a push's
`dxC`): `to_ln` with the pushes' facts `BinL`. -/
theorem cnt_ln (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hA : A = BIN.t2x ∨ (∃ i < 6, A = (BIN.P i).pdC ∨ A = (BIN.P i).dxC)) {j : Nat}
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hAt : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d ∧ BinL a g) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (BIN.P j).lnC.i))
    (hok : edgeOk2 BIN.cntS A (BIN.P j).lnC 26 Sy lims = true) (hw : writesWithin Sy stk = true)
    (hx : observed h (kidJ a j) = observed sp (kidJ a j)) (hlt : h.pending.length < 4) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).lnC
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes h g d)
      (gOf BIN.cntS (A.envAt k g st.data)) st' := by
  have hs : Std A ∧ A.rs[own 0]? = some (3, 288) ∧ A.rs.length = 26 ∧ A.dirty.tail = [(24, 0, 1)] ∧
      ∀ g, (A.regions g)[24]? = some (g taskG, 1) := by
    rcases hA with rfl | ⟨i, hi, rfl | rfl⟩
    · exact ⟨cut2_std, rfl, rfl, rfl, cut3_task⟩
    · exact ⟨cut2_std, rfl, rfl, rfl, cut3_task⟩
    · exact ⟨cut2_std, rfl, rfl, rfl, cut3_task⟩
  exact to_ln (B := (BIN.P j).lnC) hpre hS hs.1 (cut2_std.with [] _) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 rfl
    (Nat.le_of_eq rfl) (fun _ => rfl) (.tail _ (.head _)) rfl rfl binL_keep hAt hm hpc hok hw hx hlt

/-- **A call of `duplex(672(%rsp), ps)` from a count's load** (`t2x`, a push's `pdC`), four scalars
waiting, back at the push's `dxC`: `duplex_call` with `BinL`. -/
theorem cnt_dx (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hSd : duplexStack + 3200 ≤ S) (hD : DuplexSpec)
    {A : Cut2} (hA : A = BIN.t2x ∨ ∃ i < 6, A = (BIN.P i).pdC) {j : Nat}
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hAt : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes sp g d ∧ BinL a g) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call duplexSym (BIN.P j).dxC.i))
    (hok : callOk2 [] [] [] A (BIN.P j).dxC 26 Sy lims duplexLim [] = true)
    (hw : writesWithin Sy stk = true) (hw' : writesWithin Sy lnLim = true)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) (hrdi : Sy.reg .rdi = some (.ptr 8 672))
    (hrsi : Sy.reg .rsi = some (.var 3)) (h4 : sp.pending.length = 4) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0)
      (BIN.P j).dxC
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧
        (BinL a g ∧ sp.pending.length = 4))
      (gC [] [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hs : Std A ∧ A.rs[own 0]? = some (3, 288) ∧ A.rs.length = 26 ∧ A.dirty.tail = [(24, 0, 1)] ∧
      (∀ g, (A.regions g)[24]? = some (g taskG, 1)) ∧ A.born = [8, 9] := by
    rcases hA with rfl | ⟨i, hi, rfl⟩
    · exact ⟨cut2_std, rfl, rfl, rfl, cut3_task, rfl⟩
    · exact ⟨cut2_std, rfl, rfl, rfl, cut3_task, rfl⟩
  have hR : ∀ x, InLim (A.envAt k g st.data) stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hs.1 hAt.fixed hAt.p.1 (by decide) h
  obtain ⟨σ, -, -, -, -, hpsAt, -⟩ := hAt.p.2.1.rt
  obtain ⟨pv, ⟨hfs1, -⟩, -⟩ := PsAt.stack hpre hpsAt (hm.sameOutside_within hAt.wf hw) (hm.kept_ro hAt.wf) hR
  exact duplex_call (A := A) (B := (BIN.P j).dxC) hpre hS hSd hD hs.1 cut2_std hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2 rfl (Nat.le_of_eq rfl) cut3_task (.tail _ (.head _)) rfl
    (List.drop_eq_nil_of_le (Nat.le_of_eq rfl))
    (o := 672) (by decide) rfl (by decide) (L := BinL a) hAt hm hpc hok hw' hrsp hrdi hrsi hfs1
    (fun _ _ _ => rfl) fun _ h _ => ⟨h, h4⟩

/-- **`dx → ln`**: after `duplex`, no scalar waiting, push `j`'s lane store. -/
theorem dx_ln (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {j : Nat} (hj : j < 6) {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).dxC
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧
        (BinL a g ∧ sp.pending.length = 4)) g st)
    {Sy : SState} (hm : Match ((BIN.P j).dxC.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (BIN.P j).lnC.i))
    (hok : edgeOk2 BIN.cntS (BIN.P j).dxC (BIN.P j).lnC 26 Sy lims = true ∧ writesWithin Sy stk = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).lnC
      (fun g d => Base m0 g d ∧
        PL rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes (duplexed sp) g d)
      (gOf BIN.cntS ((BIN.P j).dxC.envAt k g st.data)) st' :=
  have h4 := hA.p.2.2.2
  cnt_ln hpre hS (.inr ⟨j, hj, .inr rfl⟩) (hA.mapP fun h => ⟨h.1, h.2.1, h.2.2.1⟩) hm hpc hok.1 hok.2
    (ProverAsm.Transcript.X64Tier.observed_duplexed h4 _) (by rw [show (duplexed sp).pending = [] from rfl]; decide)

/-- **`ln → rv`**: push `j`'s lane store with `c` scalars waiting, its node stored, the call of
`do_reserve_and_handle`, back at `rvC` with room for the push (or stopped). -/
theorem bin_ln_rv (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hres : TranscriptTier.ReserveSpec rt Sr)
    {j : Nat} (hj : j < 6) {dx rv ph : SState} {lnw : Nat → SState × SState} (hp : BIN.PushOk j dx rv ph lnw)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).lnC
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) (.send (kidJ a j) kr)
        sp bytes h g d) g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match ((BIN.P j).lnC.envAt k g st.data) (lnw c).1 st1.data)
    (hpc : Stop.Ok ((BIN.P j).lnC.envAt k g st.data) k st1 (.call TranscriptTier.reserveSym (BIN.P j).rvC.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0)
      (BIN.P j).rvC
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes g d)
      (gC [] [] [] ((BIN.P j).lnC.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 :=
  have hok := hp.ln c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)
  ln_rv (A := (BIN.P j).lnC) (Rv := (BIN.P j).rvC) hpre hS hSr hres (cut2_std.with [] _) cut2_std rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl cut3_task (.tail _ (.head _)) rfl
    (List.drop_eq_nil_of_le (Nat.le_of_eq rfl)) (fun _ h => h.lanes hj) hA hc hm hpc hok.1.1 hok.1.2.2.1 hok.1.2.2.2.2.1 hok.2

/-- **`ln → hd`**: push `j`'s lane store with `c` scalars waiting and room for 24 bytes, its node
stored, the push's head. -/
theorem ln_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {j : Nat} (hj : j < 6) {dx rv ph : SState} {lnw : Nat → SState × SState} (hp : BIN.PushOk j dx rv ph lnw)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).lnC
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) (.send (kidJ a j) kr)
        sp bytes h g d) g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match ((BIN.P j).lnC.envAt k g st.data) (lnw c).2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + (BIN.P j).hdC.i))
    (hcond : fullC.eval ((BIN.P j).lnC.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).hdC
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes g d)
      (gOf (pushσ 146) ((BIN.P j).lnC.envAt k g st.data)) st' :=
  have hok := (hp.ln c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)).1
  ln_push (A := (BIN.P j).lnC) (P := (BIN.P j).hdC) hpre hS (cut2_std.with [] _) cut2_std rfl rfl rfl
    (fun _ => rfl) rfl (by decide) (by decide) rfl rfl rfl cut3_task (.tail _ (.head _)) rfl
    (List.drop_eq_nil_of_le (Nat.le_of_eq rfl)) (List.mem_append_right _ (List.mem_singleton_self _)) binL_keep (fun _ h => h.lanes hj) hA hc hm hpc hok.2.1 hok.2.2.2.1
    hok.2.2.2.2.2 hcond

/-- **`rv → hd`**: after `do_reserve_and_handle`, push `j`'s head. -/
theorem rv_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {j : Nat} {dx rv ph : SState} {lnw : Nat → SState × SState} (hp : BIN.PushOk j dx rv ph lnw)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).rvC
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes g d) g st)
    (hm : Match ((BIN.P j).rvC.envAt k g st.data) rv st'.data) (hpc : st'.pc = Host.addrOf (k + (BIN.P j).hdC.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).hdC
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes g d)
      (gOf (pushσ 146) ((BIN.P j).rvC.envAt k g st.data)) st' :=
  rv_push (A := (BIN.P j).rvC) (P := (BIN.P j).hdC) hpre hS cut2_std cut2_std rfl rfl rfl cut3_task rfl
    (by decide) (by decide) rfl rfl rfl cut3_task (.tail _ (.head _)) rfl
    (List.drop_eq_nil_of_le (Nat.le_of_eq rfl)) (List.mem_append_right _ (List.mem_singleton_self _)) binL_keep hA hm hpc hp.rv.1 hp.rv.2.1 hp.rv.2.2

/-- **`hd → pd`**: push `j`'s node pushed, at the count's load: `PR` with the node sent, the
`ProverState` holding the sponge that observed it, `BinL`. -/
theorem hd_pd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {j : Nat} (hj : j < 6) {dx rv ph : SState} {lnw : Nat → SState × SState} (hp : BIN.PushOk j dx rv ph lnw)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).hdC
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (BinL a) (kidJ a j) kr sp bytes g d) g st)
    (hm : Match ((BIN.P j).hdC.envAt k g st.data) ph st'.data) (hpc : st'.pc = Host.addrOf (k + (BIN.P j).pdC.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P j).pdC
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr (observed sp (kidJ a j))
        (bytes ++ (kidJ a j).toBytes) (observed sp (kidJ a j)) g d ∧ BinL a g)
      (gOf [] ((BIN.P j).hdC.envAt k g st.data)) st' :=
  push_to (A := (BIN.P j).hdC) (B := (BIN.P j).pdC) hpre hS cut2_std cut2_std rfl rfl rfl cut3_task
    (by interval_cases j <;> decide) cut3_task (.tail _ (.head _))
    (fun _ h => h.lanes hj) hA hm hpc hp.ph.2.2 (by decide) (fun _ _ => rfl) id hp.ph.1 hp.ph.2.1
    (fresh2_none (Nat.le_of_eq rfl)) (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [show List.drop 17 (BIN.P j).pdC.bounds = [] from List.drop_eq_nil_of_le (Nat.le_of_eq rfl)]
      exact List.not_mem_nil)) fun hpr hla => ⟨hpr, hla⟩

end

end

end ProverAsm.Bus.X64.Products.R
