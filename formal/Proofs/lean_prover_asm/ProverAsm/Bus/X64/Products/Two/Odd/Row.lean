module

public import ProverAsm.Bus.X64.Products.Two.Odd.Steps
public import ProverAsm.Bus.X64.Products.Two.Odd.First
public import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Heavy

/-!
# The odd last row of a first message: from its loads to the gathered message

`odd_row`: from 4178 to 4824 the summand of the row without a partner, with its two factors, is added to the gathered message. `odd_place` has what the arithmetic's templates read: the row's and the factors' limbs, and the constants.
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open ProverAsm.Statement.TranscriptTier (VecHdr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Runtime hiding windowRows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (limbWord es_one limb_word)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Bus.X64.Rms (incr)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverAsm.Model.Gkr (SplitEq Msg add4 quarticSummand LayerState)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The function's constant `j`, with its bytes. -/
def con (j : Nat) : Label × List UInt8 := productsRodata.getD j ("", [])

/-- The address of a constant. -/
def conA [Kraken.Labels] (j : Nat) : BitVec 64 := (Kraken.Labels.label! (con j).1).toBitVec

/-- The ranges of the frame that change from the row's loads on. -/
def sumL : List (Nat × Nat) := [(40, 56), (96, 112), (128, 192), (224, 240), (608, 624), (1088, 1184), (2208, 2240)]

/-- **The row's share of the message**, as the model has it. -/
def rowMsg (eq : SplitEq) (values : Array E) (p : Nat) : Msg := eq.sum (p, p + 1) fun pair w ↦ quarticSummand (LayerState.lines values pair fun _ ↦ 1) w

/-- The ghosts at the row's loads. -/
def rowVs [Kraken.Labels] (eq : SplitEq) (M : Msg) (n p : Nat) (vp lo hi bp w : BitVec 64) : List (BitVec 64) :=
  [off vp (192 * p), off lo (24 * (p % 2 ^ eq.loBits)), off hi (24 * (p / 2 ^ eq.loBits)), conA 5, conA 7, conA 4, conA 8, 0, bp, lo, BitVec.ofNat 64 (3 * (p % 2 ^ eq.loBits)), hi, BitVec.ofNat 64 p, BitVec.ofNat 64 (8 * p), BitVec.ofNat 64 n,
    BitVec.ofNat 64 (p / 2 ^ eq.loBits), BitVec.ofNat 64 eq.hi.size, BitVec.ofNat 64 eq.loBits, BitVec.ofNat 64 (p + 1), 0, BitVec.ofNat 64 ((p / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits), w, 1] ++ (List.range 12).map (msgW M)

end

public section

theorem con_mem : ∀ j ∈ [4, 5, 7, 8], con j ∈ productsRodata := by decide +kernel

theorem con_len : (con 5).2.length = 32 ∧ (con 7).2.length = 32 ∧ (con 4).2.length = 32 ∧ (con 8).2.length = 8 := by decide +kernel

theorem con_label : (con 5).1 = ".LCPI384_5" ∧ (con 7).1 = ".LCPI384_7" ∧ (con 4).1 = ".LCPI384_4" ∧ (con 8).1 = ".LCPI384_8" := by decide +kernel

theorem con_align : tableAlign (con 5).1 = 32 ∧ tableAlign (con 7).1 = 32 := by decide +kernel

/-- The constants' words. -/
def conV (j : Nat) : List Nat := if j = 5 then [tab0, tab1, tab0, tab1] else if j = 8 then [1] else [0, 0, 1, 0]

theorem con_word : ∀ j ∈ [4, 5, 7, 8], ∀ u < (conV j).length, ∀ i < 8, (con j).2[8 * u + i]? = some (Sym.byteOf (BitVec.ofNat 64 ((conV j).getD u 0)) i) := by decide +kernel

theorem lwk_limb (v : E) {l : Nat} (hl : l < 3) : lwk l v = limbWord v ⟨l, hl⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [lwk_eq hl]
  rfl

/-- A limb of an element of an array in memory. -/
theorem el_word {d : DataMem} {a : BitVec 64} {xs : Array E} (h : EsAt d a xs.toList) {i j : Nat} (hi : i < xs.size) (hj : j < 3) : WordAt d (off a (24 * i) + BitVec.ofNat 64 (8 * j)) 8 (lwk j (xs.getD i 0)).toNat := by
  have h1 := (limb_word (es_one h (i := i) (by rw [Array.length_toList]; exact hi)) ⟨j, hj⟩).word
  rw [lwk_limb _ hj]
  simpa [Array.getD, hi, off] using h1

/-- **The row's message**, a coefficient at a time. -/
theorem row_msg (eq : SplitEq) (values : Array E) (p : Nat) (k : Fin 4) :
    rowMsg eq values p k = eq.hi.getD (p / 2 ^ eq.loBits) 0 * (0 + incr (arith 1 2 (rowX values p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)) k.val) := by
  rw [rowMsg, odd_sum, odd_summand 1 2, zero_add]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 m : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold own : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {n p : Nat} {vp lo hi bp w : BitVec 64} {eq : SplitEq} {W : EqBufs} {t : Nat} {b : TreeBufs} {s : Layer} {u : Array E} {i : Nat} {M : Msg}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own

/-- **A constant of the function** is in place, and none of the stack. -/
theorem con_seen (H : Home') (hk : Kept' m) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) {j : Nat} (hj : j ∈ [4, 5, 7, 8]) (h0 : 0 < (con j).2.length) :
    Seen S m0 m.dmem (conA j, (con j).2.length) ∧ (conA j).toNat % tableAlign (con j).1 = 0 ∧ ∀ u < (conV j).length, ByteWord m.dmem (conA j + BitVec.ofNat 64 (8 * u)) 8 (BitVec.ofNat 64 ((conV j).getD u 0)) := by
  have hm := con_mem j hj
  have hmem : (conA j, (con j).2.length) ∈ readOnly := List.mem_append_right _ (List.mem_map.mpr ⟨con j, hm, rfl⟩)
  have hnow := fun q (hq : InRange (conA j) (con j).2.length q) ↦ Rt.now H hk ⟨_, hmem, hq⟩
  have htab := hT (con j) hm
  refine ⟨⟨h0, (Rt.off _ hmem).1, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2⟩, htab.1.2, fun u hu i hi ↦ ?_⟩
  have hw := con_word j hj u hu i hi
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (hnow _ (inRange_lt' hlt)).1]
  refine (htab.1.1 (8 * u + i) hlt).trans ?_
  rw [he]

/-- A piece of a held buffer, as a region of a template. -/
theorem buf_seen (H : Home') (hk : Kept' m) {c : Buf} {z o n : Nat} (hc : ∀ x ∈ c.block z, x ∈ own) (ho : o + n ≤ z * c.cap) (hn : 0 < n) : Seen S m0 m.dmem (off c.ptr o, n) := by
  have hb : (c.ptr, z * c.cap) ∈ own := hc _ (by rw [Buf.block, ite_eq_right (fun h ↦ by rw [h, Nat.mul_zero] at ho; omega)]; exact List.mem_singleton_self _)
  exact (own_seen H hk hb).part ho hn

/-- What the row's code reads: the row's scalars, the two factors' tables, and their places in held blocks. -/
structure RowIn (m0 : MachineData) (eq : SplitEq) (W : EqBufs) (values : Array E) (c : Buf) (n p : Nat) (M : Msg) (hold : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  size : values.size = n ∧ n = 8 * p + 4 ∧ p < 2 ^ 11
  values : EsAt m.dmem c.ptr values.toList ∧ n ≤ c.cap ∧ ∀ x ∈ c.block 24, x ∈ hold
  lo : EsAt m.dmem W.lo.ptr eq.lo.toList ∧ eq.lo.size ≤ W.lo.cap ∧ ∀ x ∈ W.lo.block 24, x ∈ hold
  hi : EsAt m.dmem W.hi.ptr eq.hi.toList ∧ eq.hi.size ≤ W.hi.cap ∧ (∀ x ∈ W.hi.block 24, x ∈ hold) ∧ eq.hi.size < 2 ^ 64
  hiW : FW m0 m 432 W.hi.ptr.toNat ∧ FW m0 m 376 eq.hi.size
  bits : FW m0 m 272 eq.loBits ∧ eq.loBits < 59
  cov : p % 2 ^ eq.loBits < eq.lo.size ∧ p / 2 ^ eq.loBits < eq.hi.size
  msg : Gathered m0 m M

set_option maxHeartbeats 1000000 in
/-- **The row's loads find their template in place.** -/
theorem row_start (H : Home') (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata) (hpc : st.pc = Host.addrOf (k + 4178))
    {values : Array E} {c : Buf} (I : RowIn m0 eq W values c n p M hold st.data) (A : AtRow m0 n p eq.loBits c.ptr W.lo.ptr st.data) :
    ∃ w, FW m0 st.data 480 w.toNat ∧ Place (ghosts m0 (rowVs eq M n p c.ptr W.lo.ptr W.hi.ptr (reg st.data .rbp) w)) st.data.dmem (rowX values p) (eq.lo.getD (p % 2 ^ eq.loBits) 0) (eq.hi.getD (p / 2 ^ eq.loBits) 0) (fun j ↦ if h : j < 4 then M ⟨j, h⟩ else 0) ∧
      RowAt rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines (l1 ++ pv.block 1 ++ l2) st.data.dmem k (ghosts m0 (rowVs eq M n p c.ptr W.lo.ptr W.hi.ptr (reg st.data .rbp) w)) fixA body
        (ghosts m0 (rowVs eq M n p c.ptr W.lo.ptr W.hi.ptr (reg st.data .rbp) w)) st := by
  obtain ⟨hsz, hn, hpl⟩ := I.size
  obtain ⟨cv1, cv2⟩ := I.cov
  have hbd := next_le p eq.loBits I.bits.2 hpl
  have hmod : p % 2 ^ eq.loBits ≤ p := Nat.mod_le _ _
  have hdiv : p / 2 ^ eq.loBits ≤ p := Nat.div_le_self _ _
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  let w : BitVec 64 := BitVec.ofNat 64 (wordOf st.data.dmem (gf m0 480) 8)
  have h480 : FW m0 st.data 480 w.toNat := ⟨fun i hi ↦ by
    have h := frameReg_map H P.kept (488 + i) (by show _ < frameSize; have : 496 ≤ frameSize := (by decide); omega)
    have e : frameBase m0 + BitVec.ofNat 64 (488 + i) = gf m0 480 + BitVec.ofNat 64 i := by rw [← H.slot 480, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← e]; exact h, (nat (wordOf_lt_pow _ _ 8)).symm⟩
  refine ⟨w, h480, ?_⟩
  set g0 := ghosts m0 (rowVs eq M n p c.ptr W.lo.ptr W.hi.ptr (reg st.data .rbp) w) with hg0
  have hmsg : ∀ j < 12, g0 (41 + j) = msgW M j := fun j hj ↦ by interval_cases j <;> rfl
  have hz : ∀ r, 53 ≤ r → g0 r = 0#64 := fun r hr ↦ by
    rw [hg0, ghosts, ite_eq_right (by omega)]
    exact List.getD_eq_default _ _ (by show 35 ≤ _; omega)
  obtain ⟨s5, a5, v5⟩ := con_seen H P.kept Rt hT (j := 5) (by decide) (by rw [con_len.1]; decide)
  obtain ⟨s7, a7, v7⟩ := con_seen H P.kept Rt hT (j := 7) (by decide) (by rw [con_len.2.1]; decide)
  obtain ⟨s4, -, v4⟩ := con_seen H P.kept Rt hT (j := 4) (by decide) (by rw [con_len.2.2.1]; decide)
  obtain ⟨s8, -, v8⟩ := con_seen H P.kept Rt hT (j := 8) (by decide) (by rw [con_len.2.2.2]; decide)
  rw [con_len.1] at s5; rw [con_len.2.1] at s7; rw [con_len.2.2.1] at s4; rw [con_len.2.2.2] at s8
  rw [con_align.1] at a5; rw [con_align.2] at a7
  have Pl : Place g0 st.data.dmem (rowX values p) (eq.lo.getD (p % 2 ^ eq.loBits) 0) (eq.hi.getD (p / 2 ^ eq.loBits) 0) (fun j ↦ if h : j < 4 then M ⟨j, h⟩ else 0) := by
    refine ⟨?_, ?_, ⟨a5, a7⟩, fun j hj ↦ ?_, fun j hj ↦ el_word I.lo.1 cv1 hj, fun j hj ↦ el_word I.hi.1 cv2 hj, rfl, fun j hj ↦ ?_, fun r h1 _ ↦ hz r h1⟩
    · show W.lo.ptr + BitVec.ofNat 64 (3 * (p % 2 ^ eq.loBits)) * BitVec.ofNat 64 8 = W.lo.ptr + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits))
      rw [← BitVec.ofNat_mul, show 3 * (p % 2 ^ eq.loBits) * 8 = 24 * (p % 2 ^ eq.loBits) by omega]
    · show W.hi.ptr + (BitVec.ofNat 64 (p / 2 ^ eq.loBits) + BitVec.ofNat 64 (p / 2 ^ eq.loBits) * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = W.hi.ptr + BitVec.ofNat 64 (24 * (p / 2 ^ eq.loBits))
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (p / 2 ^ eq.loBits + p / 2 ^ eq.loBits * 2) * 8 = 24 * (p / 2 ^ eq.loBits) by omega]
    · have h1 := el_word I.values.1 (i := 8 * p + j / 3) (j := j % 3) (by omega) (Nat.mod_lt _ (by decide))
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (8 * p + j / 3) + 8 * (j % 3) = 192 * p + 8 * j by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at h1
      exact h1
    · rw [hmsg j hj, msgW]
      show _ = lwk (j % 3) (if h : j / 3 < 4 then M ⟨j / 3, h⟩ else 0)
      rw [dite_eq_left (by omega : j / 3 < 4), lwk_limb _ (Nat.mod_lt _ (by decide))]
      congr 3
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨Pl, ⟨?_, fun _ _ ↦ rfl⟩⟩
  have hrs : body.regions g0 = frameReg m0 :: rowRs g0 := rfl
  have inh : ∀ x ∈ hold, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ P.mem hx
  have hb0 : (body.envAt k g0 st.data).base 4 = conA 5 ∧ (body.envAt k g0 st.data).base 5 = conA 7 ∧ (body.envAt k g0 st.data).base 6 = conA 4 ∧ (body.envAt k g0 st.data).base 7 = conA 8 :=
    ⟨base_at (i := 3) hrs rfl, base_at (i := 4) hrs rfl, base_at (i := 5) hrs rfl, base_at (i := 6) hrs rfl⟩
  obtain ⟨b4, b5, b6, b7⟩ := hb0
  refine ChainAt.enter P hpc hrs (fun r hr ↦ ?_) (fun r hr ↦ ?_) (Cut2.match_of (fun q hq ↦ ?_) (fun x hx ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) fun q hq ↦ ?_)
  · have : r < 7 := hr
    interval_cases r <;> decide
  · simp only [rowRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact buf_seen H P.kept (fun x hx ↦ inh x (I.values.2.2 x hx)) (by have := I.values.2.1; omega) (by decide)
    · exact buf_seen H P.kept (fun x hx ↦ inh x (I.lo.2.2 x hx)) (by have := I.lo.2.1; omega) (by decide)
    · exact buf_seen H P.kept (fun x hx ↦ inh x (I.hi.2.2.1 x hx)) (by have := I.hi.2.1; omega) (by decide)
    · exact s5
    · exact s7
    · exact s4
    · exact s8
  · simp only [body, mkO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · rfl
    · exact A.rcx
    · exact A.rax
    · refine A.r11.trans ?_
      show _ = (body.envAt k g0 st.data).base 1 + BitVec.ofNat 64 88
      rw [base_at (i := 0) hrs rfl]
      show _ = c.ptr + BitVec.ofNat 64 (192 * p) + BitVec.ofNat 64 88
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact A.r10
    · exact A.accs.1.trans (hz 53 (by decide)).symm
    · exact A.accs.2.trans (hz 54 (by decide)).symm
  · have fr : ∀ {o : Nat} {v : Sym}, FW m0 st.data o (v.eval (body.envAt k g0 st.data)).toNat → ∀ i < 8, st.data.dmem.get? ((body.envAt k g0 st.data).base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf (v.eval (body.envAt k g0 st.data)) i) := fun h i hi ↦ by
      have := frame_in (k := k) (st := st) H hrs (.of h rfl) i hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have cn : ∀ {r o : Nat} {a v : BitVec 64}, (body.envAt k g0 st.data).base r = a → ByteWord st.data.dmem (a + BitVec.ofNat 64 o) 8 v → ∀ i < 8, st.data.dmem.get? ((body.envAt k g0 st.data).base r + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := fun hb h i hi ↦ by
      have := h i hi
      rw [hb]
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have fz : ∀ {o : Nat} {v : Sym}, v.eval (body.envAt k g0 st.data) = 0#64 → FW m0 st.data o 0 → FW m0 st.data o (v.eval (body.envAt k g0 st.data)).toNat := fun e h ↦ by rw [e]; exact h
    have fn : ∀ {o x : Nat}, x < 2 ^ 64 → FW m0 st.data o x → FW m0 st.data o (BitVec.ofNat 64 x).toNat := fun hx h ↦ by rw [nat hx]; exact h
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [constW, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact cn b4 (v5 0 (by decide))
        · exact cn b4 (v5 1 (by decide))
        · exact cn b4 (v5 2 (by decide))
        · exact cn b4 (v5 3 (by decide))
        · exact cn b5 (v7 0 (by decide))
        · exact cn b5 (v7 1 (by decide))
        · exact cn b5 (v7 2 (by decide))
        · exact cn b5 (v7 3 (by decide))
        · exact cn b6 (v4 0 (by decide))
        · exact cn b6 (v4 1 (by decide))
        · exact cn b6 (v4 2 (by decide))
        · exact cn b6 (v4 3 (by decide))
        · exact cn b7 (v8 0 (by decide))
      · rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact fr (o := 432) (v := .var 29) I.hiW.1
            · exact fr (o := 448) (v := .var 33) (fn (by omega) A.block)
            · exact fr (o := 376) (v := .var 34) (fn I.hi.2.2.2 I.hiW.2)
            · exact fr (o := 272) (v := .var 35) (fn (by have := I.bits.2; omega) I.bits.1)
            · exact fr (o := 296) (v := .var 36) (fn (by omega) A.stops.1)
            · exact fr (o := 424) (v := .var 36) (fn (by omega) A.stops.2)
            · exact fr (o := 440) (v := .var 38) (fn (hbd.2.trans (by decide)) A.next)
            · exact fr (o := 216) (v := .var 32) (fn (by omega) A.size)
            · exact fr (o := 384) (v := .var 30) (fn (by omega) A.pair)
            · exact fr (o := 480) (v := .var 39) h480
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            have hj := List.mem_range.mp hj
            refine fr (v := .var (41 + j)) ?_
            show FW m0 st.data _ (g0 (41 + j)).toNat
            rw [hmsg j hj]
            exact I.msg j hj
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          exact fr (v := .lit 0) (fz rfl (A.zeros _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))
    · obtain ⟨⟨o, j⟩, hj, rfl⟩ := List.mem_map.mp hx
      refine fr (v := .var (55 + j)) (fz (hz _ (by show 53 ≤ 55 + j; omega)) (A.zeros _ (List.mem_append_left _ ?_)))
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hj)
  · simp only [body, mkO, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact b4.trans (by rw [conA, con_label.1])
    · exact b5.trans (by rw [conA, con_label.2.1])
    · exact b6.trans (by rw [conA, con_label.2.2.1])
    · exact b7.trans (by rw [conA, con_label.2.2.2])
  · exact Pl.al_ok hrs (fun _ _ _ ↦ rfl) q hq
  · exact Pl.bd_ok H hrs q hq

set_option maxHeartbeats 1000000 in
/-- **The odd last row** (4178 to 4824): its share is added to the gathered message. -/
theorem odd_row (H : Home') (hp : Placed productsCode k) (P : Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly) (hT : TablesAt m0 S productsRodata)
    (hpc : st.pc = Host.addrOf (k + 4178)) (h13 : reg h0 .r13 = BitVec.ofNat 64 576460752303423488) {values : Array E} {c : Buf} (I : RowIn m0 eq W values c n p M hold st.data) (A : AtRow m0 n p eq.loBits c.ptr W.lo.ptr st.data) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 4824) → Path' LoopW.wr hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 sumL st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 eq.loBits → Gathered m0 st'.data (add4 M (rowMsg eq values p)) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨w, h480, Pl, R⟩ := row_start H P Rt hT hpc I A
  have hbd := next_le p eq.loBits I.bits.2 I.size.2.2
  have hpl := I.size.2.2
  have hdiv : p / 2 ^ eq.loBits ≤ p := Nat.div_le_self _ _
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  refine row_sums H hp Pl (by show BitVec.ofNat 64 (p + 1) = BitVec.ofNat 64 p + 1#64; rw [BitVec.ofNat_add]) R hs fun st1 g1 R1 I1 s1 ↦ ?_
  refine row_end H hp Pl ?_ ?_ R1 I1 s1 fun st2 g2 R2 hw s2 ↦ ?_
  · show (BitVec.ofNat 64 (p / 2 ^ eq.loBits)).toNat < (BitVec.ofNat 64 eq.hi.size).toNat
    rw [nat (by omega), nat I.hi.2.2.2]
    exact I.cov.2
  · show (BitVec.ofNat 64 (p + 1)).toNat ≤ (BitVec.ofNat 64 ((p / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits)).toNat
    rw [nat (by omega), nat (hbd.2.trans (by decide))]
    exact hbd.1
  have hrs := R2.chain.regions
  have hm := R2.chain.m
  have fx : ∀ r, 17 ≤ r → r < 53 → g2 r = ghosts m0 (rowVs eq M n p c.ptr W.lo.ptr W.hi.ptr (reg st.data .rbp) w) r := fun r h1 h2 ↦ R2.fix r (keep_mem.2 r h1 h2)
  have word : ∀ {o : Nat} {v : Nat}, fw o (.var v) ∈ last.words → FW m0 st2.data o (g2 v).toNat := fun {o v} hmem ↦ by
    refine ByteWord.word fun i hi ↦ ?_
    have h := hm.known _ hmem i hi
    have hb : (last.envAt k g2 st2.data).base 0 = frameBase m0 := by
      show (((last.regions g2)[0]?).map (·.1)).getD 0 = _
      rw [hrs]
      rfl
    have h' : st2.data.dmem.get? ((last.envAt k g2 st2.data).base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf (g2 v) i) := h
    rw [hb, BitVec.ofNat_add, ← BitVec.add_assoc, H.slot] at h'
    exact h'
  have w480 : FW m0 st2.data 480 w.toNat := by
    have h := word (o := 480) (v := 39) List.mem_cons_self
    rw [fx 39 (by decide) (by decide)] at h
    exact h
  have hf : FrSame m0 sumL st.data.dmem st2.data.dmem := fun i hi hL ↦ by
    by_cases h : 480 ≤ i ∧ i < 488
    · have e1 := ByteWord.of (v := w) h480 rfl (i - 480) (by omega)
      have e2 := ByteWord.of (v := w) w480 rfl (i - 480) (by omega)
      rw [← gf_add, show 480 + (i - 480) = i by omega] at e1 e2
      rw [e1, e2]
    · refine R2.chain.frame i hi fun r hr ↦ ?_
      simp only [chainL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hL _ (by decide)
      · exact hL _ (by decide)
      · exact hL _ (by decide)
      · exact hL _ (by decide)
      · show i < 480 ∨ 488 ≤ i; omega
      · exact hL _ (by decide)
      · exact hL _ (by decide)
      · exact hL _ (by decide)
  have r14 : reg st2.data .r14 = g2 35 := hm.regs .r14 (.var 35) rfl
  have rbp : reg st2.data .rbp = g2 26 := hm.regs .rbp (.var 26) rfl
  have r13 : reg st2.data .r13 = BitVec.ofNat 64 576460752303423488 := hm.regs .r13 (.lit 576460752303423488) rfl
  rw [fx 35 (by decide) (by decide)] at r14
  rw [fx 26 (by decide) (by decide)] at rbp
  refine cont st2 R2.chain.pc (R2.chain.path H (psIn g m0) P hf (by decide) rbp (r13.trans (h13.symm.trans P.r13.symm))) hf (fun _ hb q hq ↦ R2.chain.same q (P.kept.own_stk H hb hq)) r14 (fun j hj ↦ ?_) s2
  have h := word (o := LoopW.accOff.getD j 0) (v := 100 + j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  rw [hw j hj] at h
  have e : msgW (add4 M (rowMsg eq values p)) j = lwk (j % 3) ((if h : j / 3 < 4 then M ⟨j / 3, h⟩ else 0) + eq.hi.getD (p / 2 ^ eq.loBits) 0 * (0 + incr (arith 1 2 (rowX values p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)) (j / 3))) := by
    have hj3 : j / 3 < 4 := by omega
    rw [msgW, ← lwk_limb _ (Nat.mod_lt _ (by decide)), dite_eq_left hj3]
    have e4 : (⟨j / 3 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨j / 3, hj3⟩ := Fin.ext (Nat.mod_eq_of_lt hj3)
    rw [e4, add4, row_msg]
  rw [e]
  exact h

end

end

end ProverAsm.Bus.X64.Products.Two.Odd

#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.odd_row
