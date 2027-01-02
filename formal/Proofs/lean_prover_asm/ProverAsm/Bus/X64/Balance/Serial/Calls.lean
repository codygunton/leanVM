module

public import ProverAsm.Bus.X64.Balance.Serial.Kit
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Bus.X64.Balance.Steps.Scan
import ProverAsm.Heavy

/-!
# The two callees of the serial pass (x86-64)

- `into_call`: `gkr::products_into` from a part of one held block to a part of another.
- `fill_call`: `LeafBlock::fill` to a part of a held block. Its inputs are the `LeafBlock`s, the columns and the constants.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Model.Bus.Leaves (LeafBlock)

public section

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {Sr : Nat} {W W' : BitVec 64 × Nat} {o n : Nat} {q : BitVec 64}

/-! ## Parts of held blocks at a call -/

theorem part_sub (b : Body c σ' lines own 8 st.data) (hW : W ∈ own) (ho : o + n ≤ W.2) : NoWrap (off W.1 o) n ∧ ∀ q, InRange (off W.1 o) n q → InRange W.1 W.2 q := by
  obtain ⟨-, hw, -⟩ := own_live b.call hW
  have hw : W.1.toNat + W.2 ≤ 2 ^ 64 := hw
  by_cases h0 : o + n < 2 ^ 64
  swap
  · have : n = 0 ∨ n ≠ 0 := by omega
    have := (own_live b.call hW).2.2.2.1
    omega
  by_cases h1 : W.1.toNat + o < 2 ^ 64
  · have e : (off W.1 o).toNat = W.1.toNat + o := toNat_add_ofNat _ _ h1
    have hn : NoWrap (off W.1 o) n := by show _ + _ ≤ _; omega
    exact ⟨hn, fun q hq ↦ (inRange_iff hw).mpr (by have := (inRange_iff hn).mp hq; omega)⟩
  · have := (own_live b.call hW).2.2.2.2.2
    omega

theorem part_offStack (hE : AtEntry c) (b : Body c σ' lines own 8 st.data) (hSr : Sr + 2464 ≤ c.S) (hW : W ∈ own) (ho : o + n ≤ W.2) : OffStack st.data Sr (off W.1 o) n := by
  have H := hE.home
  have h1 := H.rsp
  have hlt := (own_live b.call hW).2.2.2.2.2
  refine ⟨(part_sub b hW ho).1, apart_part ?_ hlt ho⟩
  have h2 := (b.call.own.stack W hW).2
  have h3 : (rspOf st.data).toNat = (rspOf c.m0).toNat - 2464 := by rw [b.call.rsp, H.sub (by omega)]
  have h4 := H.sub (n := c.S) le_rfl
  have h5 : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - 2464 - Sr := by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h3]
  unfold Apart at h2 ⊢
  rw [h4] at h2
  rw [h5]
  omega

/-- A part of a held block is in no constant. -/
theorem part_ro (hE : AtEntry c) (b : Body c σ' lines own 8 st.data) (hW : W ∈ own) (ho : o + n ≤ W.2) (hq : InRegions roRs q) : ¬ InRange (off W.1 o) n q := fun h ↦ own_ro hE b hW ((part_sub b hW ho).2 q h) hq

/-- It is apart from the GOT slots. -/
theorem part_got (b : Body c σ' lines own 8 st.data) {l : Label} (hl : l ∈ runtimeSyms) (hW : W ∈ own) (ho : o + n ≤ W.2) : Apart (gotAddr l) 8 (off W.1 o) n := by
  obtain ⟨-, -, -, -, h0, hlt⟩ := own_live b.call hW
  exact (apart_part (got_own_apart b.call hl hW (k := W.2) le_rfl h0).symm hlt ho).symm

omit [Host] in
theorem intoRodata_sub : ∀ t ∈ productsIntoRodata, t ∈ balanceRodata := by decide +kernel

omit [Host] in
/-- The constants at the entry. -/
theorem tables_entry [Kraken.Labels] (h : AtEntry c) : TablesAt c.m0 c.S balanceRodata := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := h.call.pre
  exact hr.1

/-- **The constants of a callee.** -/
theorem rodata_call (hE : AtEntry c) (b : Body c σ' lines own 8 st.data) (hSr : Sr + 2464 ≤ c.S) {ts : List (Label × List UInt8)} (ht : ∀ t ∈ ts, t ∈ balanceRodata) : TablesAt st.data Sr ts := by
  have hr : ∀ r ∈ tableRegions ts, r ∈ roRs := fun r hr ↦ by
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
    exact const_region (ht t h)
  exact ((roAt_entry hE).sub hr).tablesAt hE.home b.call (by omega) hSr fun t h ↦ tables_entry hE t (ht t h)

/-! ## `products_into` -/

/-- **The call of `gkr::products_into`**, from `cur` in a part of the block `W` to a part of the block `W'`. -/
theorem into_call (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (b : Body c σ' lines own 8 st.data)
    (hpc : st.pc = Kraken.label! productsIntoLabel) (hW : W ∈ own) (hW' : W' ∈ own) (hne : W ≠ W') {o o' : Nat} {cur : List E} (hdi : reg st.data .rdi = off W.1 o) (hsi : (reg st.data .rsi).toNat = cur.length)
    (hdx : reg st.data .rdx = off W'.1 o') (hcx : (reg st.data .rcx).toNat = cur.length / 4) (h1 : o + 24 * cur.length ≤ W.2) (h2 : o' + 24 * (cur.length / 4) ≤ W'.2) (hcur : EsAt st.data.dmem (off W.1 o) cur) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ Body c σ' lines own 0 st'.data ∧ EsAt st'.data.dmem (off W'.1 o') (mulPairsA (mulPairsA cur.toArray)).toList ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (off W'.1 o') (24 * (cur.length / 4)) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      FrSame c.m0 2456 (2456 + 8 + 64) [] st.data.dmem st'.data.dmem) st := by
  have H := hE.home
  have hr1 := H.rsp
  have hrt := b.call.rtPre H (Sr := Sr) (by omega) hSr
  have hown : ∀ q, InRange (off W'.1 o') (24 * (cur.length / 4)) q → ¬ σ'.own q := fun q hq ↦ (live_byte b.call.la (b.call.own.live W' hW') ((part_sub b hW' h2).2 q hq)).2
  have hro : RegionsApart (tableRegions productsIntoRodata) [(off W.1 o, 24 * cur.length), (off W'.1 o', 24 * (cur.length / 4))] := fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ ↦ by
    have hq : InRegions roRs q := by
      obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, const_region (intoRodata_sub t h), hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact part_ro hE b hW h1 hq hq'
    · exact part_ro hE b hW' h2 hq hq'
  have hwap : Apart W.1 W.2 W'.1 W'.2 := by
    have := List.pairwise_iff_getElem.mp b.call.own.apart
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hW
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hW'
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact this i j hi hj h
    · subst h; exact absurd rfl hne
    · exact (this j i hj hi h).symm
  have hap : Apart (off W.1 o) (24 * cur.length) (off W'.1 o') (24 * (cur.length / 4)) := (apart_part (apart_part hwap (own_live b.call hW).2.2.2.2.2 h1).symm (own_live b.call hW').2.2.2.2.2 h2).symm
  have hmem : "memcpy" ∈ runtimeSyms := by decide
  have hpre : ProductsIntoPre c.rt Sr cur st.data := by
    unfold ProductsIntoPre
    rw [hdi, hdx]
    refine ⟨⟨b.call.rule H (by decide) (by omega), Runtime.DataOk.of_inv hrt.2.1 fun q hq ↦ hq.elim (hrt.2.2.2.1 q) (hown q)⟩, hrt.1, ⟨rodata_call hE b hSr intoRodata_sub, hro⟩, hsi, hcur, hcx, fun i hi ↦ ?_, part_offStack hE b hSr hW h1,
      part_offStack hE b hSr hW' h2, hap, ⟨fun l hl ↦ ?_, List.pairwise_singleton _ _⟩, ?_⟩
    · exact mapped_in (own_live b.call hW').1 ((part_sub b hW' h2).2 _ (inRange_lt' hi))
    · obtain rfl := List.mem_singleton.mp hl
      obtain ⟨g1, g2, g3⟩ := (got_at b.call).1 _ hmem
      refine ⟨ProverAsm.Runtime.bytesAt_of_word g1, g2, ?_, fun a ha ↦ ?_⟩
      · exact Fragment.apart_of_disjoint (by decide) (by omega) g2 (by show _ + _ ≤ _; have := hrt.1.1; have := hrt.1.2.1; rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans hrt.1.1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (rspOf st.data).isLt; omega)]; omega)
          fun q hq hq' ↦ by have := hrt.2.2.2.2.2 _ hmem _ hq; rw [eq_add_off] at this; exact this hq'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact part_got b hmem hW h1
        · exact part_got b hmem hW' h2
    · have := (own_live b.call hW).2.2.2.1
      omega
  have hrun := hpi cur st.data hpre
  rw [← hpc] at hrun
  refine hrun.mono fun st' ⟨p1, p2, p3, _, _, p4, p5, p6⟩ ↦ ?_
  rw [hdx] at p4 p5
  have hsp : rspOf st'.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, b.call.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have hst : ∀ q, scratch st.data Sr q → (rspOf c.m0).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2464 := fun q hq ↦ by
    have h4 := (b.call.callee_stk H hSr).mp hq
    omega
  refine ⟨p1, b.walk hE (by omega) hsp (p3.trans b.call.df.symm) p6.2 p5 fun q hq ↦ ?_, p4, p6.1, fun q hq hn ↦ p5 q fun hx ↦ hx.elim hn fun hx ↦ hq (H.stkR.mpr (by have := hst q hx; omega)), fun i hi _ ↦ p5 _ fun hx ↦ ?_⟩
  · rcases hq with hq | hq
    · exact .inr (.inr ⟨W', hW', (part_sub b hW' h2).2 q hq⟩)
    · have h3 := hst q hq
      exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have h4 := (H.pushes (by omega)).mp hx; omega⟩
  · rcases hx with hx | hx
    · have hst := (slot_cases H hE.args (F := 2456) (by omega) hi).1
      exact (b.call.own_src hW' ((part_sub b hW' h2).2 _ hx)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    · exact slot_scratch H hE.args (F := 2456) b.call hSr hi hx

/-! ## `LeafBlock::fill` -/

/-- **What `fill` reads**: the `LeafBlock`s and the columns' slices, the call's inputs, the constants. -/
@[expose] def fillIns [Kraken.Labels] (c : Call) (s : BusState) (B : Blk) (q : BitVec 64) : Prop := InRegions (B.blocks c.a s) q ∨ c.a.inputs q ∨ InRegions roRs q

/-- Such a byte is data memory now, none of the runtime's, off the stack, and in no other held block. -/
theorem fillIns_ok (hE : AtEntry c) {s : BusState} {B : Blk} (b : Body c σ' lines own 8 st.data) (hSr : Sr + 2464 ≤ c.S) (hBo : ∀ x ∈ B.blocks c.a s, x ∈ own) (hq : fillIns c s B q) :
    (st.data.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ scratchRet st.data Sr q ∧ ∀ x ∈ own, x ∉ B.blocks c.a s → ¬ InRange x.1 x.2 q := by
  have H := hE.home
  have stk : ¬ scratchRet c.m0 c.S q → ¬ scratchRet st.data Sr q := fun h hx ↦ h (stk_ret H (b.call.callee_ret H (by omega) hSr hx))
  have ro : RoByte c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 q → (st.data.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ scratchRet st.data Sr q ∧ ∀ x ∈ own, x ∉ B.blocks c.a s → ¬ InRange x.1 x.2 q := fun r ↦ by
    have hsrc : ¬ (RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions c.a.ps.heap.blocks q) := by
      rintro ((hx | hx | ⟨i, hi, hx⟩) | ⟨x, hx, hin⟩)
      · exact r.own hx
      · exact not_none_of_some r.map hx
      · obtain ⟨x, hx, hin⟩ := line_region hi hx
        exact r.reg ⟨x, List.mem_append_left _ hx, hin⟩
      · exact r.reg ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hin⟩
    have hrt : ¬ RtMem σ' c.T lines st.data.dmem q := fun hx ↦ hsrc (b.call.back hx)
    refine ⟨?_, fun hx ↦ hrt (.inl hx), stk r.stk, fun x hx _ hin ↦ hsrc (b.call.own_src hx hin)⟩
    cases e : st.data.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hrt
    | some _ => rfl
  rcases hq with ⟨x, hx, hin⟩ | hq | hq
  · have hl := live_byte b.call.la (b.call.own.live x (hBo x hx)) hin
    exact ⟨hl.1, hl.2, stk (b.call.own_stk H (hBo x hx) hin), fun y hy hny hin' ↦ hny (own_eq b.call (hBo x hx) hy hin hin' ▸ hx)⟩
  · exact ro (input_ro hE hq)
  · exact ro (roByte_of H (roAt_entry hE) hq)

/-- Each `LeafBlock` reads within the columns. -/
theorem lb_reads (hE : AtEntry c) (s : BusState) : ∀ x ∈ lbsOf c.a s, Reads (allCols c.a) (2 ^ 20) x ∧ x.side < 3 := fun x hx ↦ by
  refine reads_sides hE.call.honest s.w.toArray s.beta x ?_
  rw [show c.a.colsA.size = c.a.cols.length by simp [BalanceArgs.colsA]]
  exact hx

omit [Host] in
theorem fillRodata_sub : ∀ t ∈ leafFillRodata, t ∈ balanceRodata := by decide +kernel

/-- **The call of `LeafBlock::fill`** on the block `j`, whose output is a part of the held block `W`. It returns, or an allocation was refused. -/
theorem fill_call (hfill : FillSpec c.rt Sr) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) {s : BusState} {B : Blk} (b : Body c σ' lines own 8 st.data) (hB : BlocksOk c s B st.data) (hBo : ∀ x ∈ B.blocks c.a s, x ∈ own)
    (hpc : st.pc = Kraken.label! fillLabel) {j : Nat} (hj : j < (lbsOf c.a s).length) (hW : W ∈ own) (hWB : W ∉ B.blocks c.a s) {o : Nat} {out : Array (Option E)} (h0 : 0 < out.size) (h4 : out.size < 4096) (ho : o + 24 * out.size ≤ W.2)
    (hout : SlotsAt st.data.dmem (off W.1 o) out) (hdi : reg st.data .rdi = off B.buf.1 (88 * j)) (hsi : reg st.data .rsi = 0) (hdx : reg st.data .rdx = off W.1 o) (hcx : (reg st.data .rcx).toNat = out.size)
    (h8 : reg st.data .r8 = B.cols) (h9 : (reg st.data .r9).toNat = c.a.cols.length + 16) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ ∃ σ'', Body c σ'' lines own 0 st'.data ∧ SlotsAt st'.data.dmem (off W.1 o) ((lbsOf c.a s)[j].fill 0 out (allCols c.a)) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ FrSame c.m0 2456 (2456 + 8 + 64) [] st.data.dmem st'.data.dmem ∧
      ∀ x, x = psRegion c ∨ x ∈ own → ∀ q, InRange x.1 x.2 q → ¬ InRange (off W.1 o) (24 * out.size) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∨ AtStop st' ∧ AllocStop st') st := by
  have H := hE.home
  have hr1 := H.rsp
  have hrt := b.call.rtPre H (Sr := Sr) (by omega) hSr
  have ok := fun q ↦ fillIns_ok (q := q) hE b hSr hBo
  have inW := (part_sub b hW ho).2
  have hcl := cols_length hE
  obtain ⟨hv, -, hl⟩ := hB.blocks
  obtain ⟨hl1, hl2, hl3⟩ := hl j hj
  have hle := hv.le
  obtain ⟨⟨r1, r2, r3⟩, r4⟩ := lb_reads hE s _ (List.getElem_mem hj)
  have hmB : ∀ x ∈ vb 88 B.buf, x ∈ B.blocks c.a s := fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)
  have hmT : ∀ x ∈ vb 48 (B.terms j), x ∈ B.blocks c.a s := fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))
  have hmC : ∀ x ∈ vb 16 (B.cols, c.a.cols.length + 16), x ∈ B.blocks c.a s := fun x hx ↦ List.mem_append_left _ hx
  have held : ∀ {p : BitVec 64} {n i : Nat}, Held (B.blocks c.a s) p n → i < n → fillIns c s B (off p i) := fun {p n i} h hi ↦ by
    rcases h with h | ⟨x, hx, rfl, h⟩
    · omega
    · exact .inl ⟨x, hx, inRange_lt' (by omega)⟩
  have hbuf := held_vb hmB hle
  have hterm := held_vb hmT hl3
  have hcols := held_vb hmC (Nat.le_refl (c.a.cols.length + 16))
  have hwr : ∀ {p : BitVec 64} {n : Nat}, Held (B.blocks c.a s) p n → NoWrap p n := fun h ↦ (held_region b (own := own) (h.elim .inl fun ⟨x, hx, e⟩ ↦ .inr ⟨x, hBo x hx, e⟩)).2
  have hpre : FillPre c.rt Sr σ' (lbsOf c.a s)[j] (B.terms j).1 0 out (colsOfCall c) (colBufsOf c) (fillIns c s B) st.data := by
    unfold FillPre FillRoom
    rw [hdi, hdx, h8]
    have e88 : off B.buf.1 (88 * j) = off B.buf.1 (88 * j) := rfl
    refine ⟨hrt, ⟨hl1, hB.colsAt⟩, by rw [hsi]; rfl, hcx, hout, h9.trans hcl.symm, ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun q hq ↦ ?_, b.call.rule H (by decide) (by omega), fun t ht ↦ ?_, ?_, fun i hi ↦ ?_, hwr hterm, fun i hi ↦ held hterm hi,
      fun i hi ↦ held hcols (by omega), fun i hi t ht ↦ ?_, Nat.lt_of_le_of_lt r1 (by decide), by decide, h4, fun t ht i hi z hz ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨part_offStack hE b hSr hW ho, fun i hi ↦ (live_byte b.call.la (b.call.own.live W hW) (inW _ (inRange_lt' hi))).2, fun l hl i hi hx ↦ ?_⟩
      have hg := (got_at b.call).2.1 W (b.call.own.live W hW) l hl i hi
      exact hg (inW _ hx)
    · obtain ⟨k1, k2, k3, k4⟩ := ok q hq
      exact ⟨k1, k2, k3, fun hx ↦ k4 W hW hWB (inW q hx)⟩
    · obtain ⟨⟨g1, g2⟩, -, g3, -⟩ := rodata_call hE b hSr fillRodata_sub t ht
      exact ⟨g1, g3, g2, fun i hi ↦ .inr (.inr ⟨_, const_region (fillRodata_sub t ht), inRange_lt' hi⟩)⟩
    · have := hwr hbuf
      have hlt : B.buf.1.toNat + 88 * (lbsOf c.a s).length ≤ 2 ^ 64 := this
      have := B.buf.1.isLt
      show _ + _ ≤ _
      rw [show (off B.buf.1 (88 * j)).toNat = B.buf.1.toNat + 88 * j from toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [off_off]
      exact held hbuf (by omega)
    · have ec : (colsOfCall c).getD i [] = (colsOfCall c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact .inr (.inl (col_inputs hE hi (by rw [ec]; exact ht)))
    · have := r3 t ht i hi
      rw [allCols_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at this
      rw [List.getD_eq_getElem?_getD]
      cases e : (colsOfCall c)[i]? with
      | none => rw [e] at this; simp at this; omega
      | some x => rw [e] at this; simp at this ⊢; omega
  have hrun := hfill σ' _ _ _ _ _ _ _ st.data hpre
  rw [← hpc] at hrun
  refine hrun.mono fun st' h ↦ h.imp_left fun ⟨p1, p2, σ'', p3, p4, p5, _, _, p6, p7, p8⟩ ↦ ?_
  rw [hdx] at p3 p6
  rw [← allCols_eq] at p6
  have hsp : rspOf st'.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, b.call.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have outOwn : ∀ q, InRange (off W.1 o) (24 * out.size) q → InRegions own q := fun q hq ↦ ⟨W, hW, inW q hq⟩
  refine ⟨p1, σ'', b.rtCall (Sr := Sr) (old := []) (new := []) hE (by omega) p3 p7 hsp p8 (fun x ↦ by rw [p5]; simp) (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ .inr (.inr (outOwn q hq))) (fun q hq ho ↦ ?_) (fun _ h ↦ h.elim)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun x hx ↦ .inl ⟨hx, List.not_mem_nil⟩) (own_nodup b.call), p6, p3.1.1, ?_, fun x hx q hq hn ↦ p3.2.2.2.1 q fun hy ↦ ?_⟩
  · exfalso
    have hq := live_byte b.call.la (b.call.own.live W hW) (inW q hq)
    exact (p4 q ho).elim hq.2 (not_none_of_some hq.1)
  · refine frSame_rt H hE.args (F := 2456) b.call (by omega) p3 fun i hi hx ↦ ?_
    have hst := (slot_cases H hE.args (F := 2456) (by omega) hi).1
    exact ((b.call.own_src hW (inW _ hx)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  · have hm : Mine c.S (balancePs c.m0) own c.m0 q := hx.elim (fun e ↦ .inr (.inl (by rw [e] at hq; exact hq))) fun h ↦ .inr (.inr ⟨x, h, hq⟩)
    obtain ⟨-, m2, -⟩ := b.call.mine H (by omega) hm
    have m3 : ¬ scratchRet c.m0 c.S q := mine_stk (bs := [x]) hE b (fun y hy ↦ List.mem_singleton.mp hy ▸ hx) (List.mem_singleton_self x) hq
    rcases hy with hy | hy | hy | hy
    · exact m2 (.inl hy)
    · exact m3 (H.stkR.mpr (by have := (b.call.callee_stk H (by omega)).mp hy; omega))
    · exact hn hy
    · exact m2 (.inr (.inl hy))

end

#guard_axioms into_call
#guard_axioms fill_call

end

end ProverAsm.Bus.X64.Balance.Serial
