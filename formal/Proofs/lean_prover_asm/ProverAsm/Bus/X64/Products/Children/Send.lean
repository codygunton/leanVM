module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Children.Model
import ProverAsm.Bus.X64.Products.Children.Walks
import all ProverAsm.Bus.X64.Products.Children.Walks
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The children are sent (2689 to 2762)

- `row_of`: a tree's state with one row left: its four children, in its block.
- `send_row`: one tree's four children go to the transcript.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.TranscriptTier (addScalarSym addScalarStack rcSize RcAt VecHdr)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the code writes up to the three values: the children and then the second challenge, the first challenge, the values. -/
def turnL : List (Nat × Nat) := [(672, 768), (1472, 1496), (2944, 3016)]

/-- **A row of four children at `p`**, in the state whose header is at the word `o` of the frame. -/
structure RowAt (S : Nat) (m0 : MachineData) (o : Nat) (p : BitVec 64) (T : Array E) (m : MachineData) : Prop where
  ptr : FW m0 m (o + 8) p.toNat
  len : FW m0 m (o + 16) 4
  size : T.size = 4
  seen : Seen S m0 m.dmem (p, 96)
  words : ∀ e < 4, ∀ l < 3, ByteWord m.dmem (p + BitVec.ofNat 64 (24 * e + 8 * l)) 8 (lwk l ((row T).getD e 0))

end

/-- The leaf of a send that another one went before. -/
def nextOk (e : Nat) (S : SState) : Bool :=
  PathLeaf S 0 [] turnL && (decide (S.reg .rbx = some (.var 19)) && decide (S.reg .rdi = some (.var 19)) && decide (S.reg .rsi = some (.ptr 0 ((672 + 24 * e + 8 : Nat) : Int))))

/-- The leaf of the send after the copy of the row of the tree `t`. -/
def firstOk (t : Nat) (S : SState) : Bool :=
  PathLeaf S 0 [(672, 768)] turnL && (decide (S.reg .rbx = some (.var 20)) && decide (S.reg .rdi = some (.var 20)) && decide (S.reg .rsi = some (.ptr 0 ((672 + 8 : Nat) : Int)))) &&
    (List.range 12).all fun j ↦ hasWord (atK t) S 0 (672 + 8 * j + 8) (.var (22 + j))

section
variable [Host] {rt : Runtime} {S Sx : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {hold l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
/-- The block of a row. -/
public theorem row_block {o i : Nat} {d : DataMem} {b : TreeBufs} {st : Layer} {Tb : Array E} (h : TreeStateAt d (gf m0 o) b st Tb i) (hg : st.groups = #[]) : (b.vp, 24 * b.vcap) ∈ b.blocks ∧ 4 ≤ b.vcap := by
  have hr : st.rows = st.values := by unfold ProverAsm.Model.Gkr.LayerState.rows; rw [hg]; rfl
  obtain ⟨⟨⟨c, c1, c2, c3, c4, -⟩, hes⟩, hcap, -⟩ := h.layer
  have h4 := h.stored
  have ec : c = b.vcap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
  rw [hr] at h4
  rw [Array.length_toList] at c4
  exact ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self, by simp only [decide_eq_true_eq]; omega⟩), by omega⟩

/-- **The row of a tree's state**: with no coordinate left and no groups, its values are the table. -/
public theorem row_of (H : Home') {own : List (BitVec 64 × Nat)} {f o : Nat} {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' lines own m) {b : TreeBufs} {st : Layer}
    {Tb : Array E} (h : TreeStateAt m.dmem (gf m0 o) b st Tb 0) (hg : st.groups = #[]) (hb : ∀ x ∈ b.blocks, x ∈ own) : RowAt S m0 o b.vp Tb m := by
  have hr : st.rows = st.values := by unfold ProverAsm.Model.Gkr.LayerState.rows; rw [hg]; rfl
  obtain ⟨⟨⟨c, c1, c2, c3, c4, -⟩, hes⟩, hcap, -⟩ := h.layer
  have h4 := h.stored
  have hrep := h.ok.rep.2.1
  have hlr : st.logicalRows = 1 := h.ok.rows
  have htab := h.ok.table
  rw [hr] at h4 hrep htab
  rw [hlr] at hrep htab
  have hsz : st.values.size = 4 := by omega
  have hls : st.values.toList.length = 4 := by rw [Array.length_toList, hsz]
  have ec : c = b.vcap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
  rw [hls] at c3 c4
  have hT : Tb.size = 4 := by rw [← htab]; unfold ProverAsm.Model.Gkr.fullT; rw [Array.size_ofFn]
  have ent : ∀ e < 4, (row Tb).getD e 0 = st.values.toList.getD e 0 := fun e he ↦ by
    have e1 : (row Tb).getD e 0 = Tb.getD e 0 := by interval_cases e <;> rfl
    rw [e1, ← htab, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by unfold ProverAsm.Model.Gkr.fullT; rw [Array.size_ofFn]; exact he), Option.getD_some]
    unfold ProverAsm.Model.Gkr.fullT
    rw [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have mem : (b.vp, 24 * b.vcap) ∈ own := hb _ (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self, by simp only [decide_eq_true_eq]; omega⟩))
  have s1 := (own_seen H hk mem).part (o := 0) (k := 96) (by simp only; omega) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s1
  refine ⟨?_, ?_, hT, s1, fun e he l hl ↦ ?_⟩
  · unfold FW; rw [gf_add]; exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c2
  · unfold FW; rw [gf_add]; exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c3
  · rw [ent e he]
    exact .of (esAt_words hes (by omega) hl) rfl

section
variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k) (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + 3184 ≤ S)
  (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem) (stop : ∀ st', ProductsRefused k s0 st' → R st')
include H hp hadd hSx Rc hrc stop

/-- **The next child is sent.** -/
theorem next_send {xs : List E} (hx : xs.length = 4) {e : Nat} (he : e < 4) (P : Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hes : EsAt st.data.dmem (gf m0 672) xs)
    (hbx : reg st.data .rbx = reg m0 .rdx) (hlen : (g.ps.proof ++ bytes).length < 2 ^ 61) {i : Nat} {S0 : SState} (hw : run productsCode jumpTargets cutsW (atS i).i (atS i).S = some [⟨[], S0, .call addScalarSym (i + 3)⟩])
    (hok : nextOk e S0 = true) (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + (i + 3)) → Path' turnL hold h0 lines (depth m0) l1 l2 σ'' pv' (observed sp (xs.getD e 0)) (bytes ++ (xs.getD e 0).toBytes) st'.data → EsAt st'.data.dmem (gf m0 672) xs →
      reg st'.data .rbx = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [nextOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨o1, ⟨o2, o3⟩, o4⟩ := hok
  have hrs : (atS i).regions (ghosts m0 [0, reg m0 .rdx]) = frameReg m0 :: [] := rfl
  refine P.run H (psIn g m0) hp hw hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ hs
    ⟨⟨0, [], depth m0 + 8, o1, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · rw [List.mem_singleton.mp hp']; exact hbx
  have hes1 := Ag.es hes (f1.ag rfl (by rw [hx]; decide))
  have hone : BytesAt st1.data.dmem (gf m0 (672 + 24 * e)) (xs.getD e 0).toBytes := by
    have := (Round.es_one hes1 (show e < xs.length by omega)).2
    rw [gf_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa using this
  refine P1.send H (psIn g m0) hadd hSx Rc hrc hl.2.2.1 (tmpl_reg hl o3) ((tmpl_reg hl o4).trans (frame_ptr H hrs _)) (by omega) hone hlen hs1 stop fun st2 σ'' pv' hpc2 P2 f2 r2 hs2 ↦ ?_
  exact cont st2 σ'' pv' (hpc2.trans hl.2.2.2) P2 (Ag.es hes1 (f2.ag rfl (by rw [hx]; decide))) ((r2 .rbx rfl).trans (tmpl_reg hl o2)) hs2

set_option maxHeartbeats 1000000 in
/-- **One tree's children are sent.** -/
theorem send_row {t : Nat} {p : BitVec 64} {Tb : Array E} (P : Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hrow : RowAt S m0 (1808 + 104 * t) p Tb st.data) (hps : FW m0 st.data 64 (reg m0 .rdx).toNat)
    (hlen : (g.ps.proof ++ bytes).length + 96 < 2 ^ 61) {i : Nat} {K0 K1 S1 S2 S3 : SState} {c0 : SBool}
    (hc0 : c0 = .or (.cmp .ult .W64 (.var 19) (.lit 3)) (.cmp .eq .W64 (.var 19) (.lit 3)) ∨ c0 = .cmp .ult .W64 (.var 19) (.lit 4))
    (hK : run productsCode jumpTargets cutsW (atK t).i (atK t).S = some [⟨[(c0, true)], K0, .at 8823⟩,
      ⟨[(c0, false)], K1, .call addScalarSym i⟩]) (hi : (atK t).ret = i)
    (h1 : run productsCode jumpTargets cutsW (atS i).i (atS i).S = some [⟨[], S1, .call addScalarSym (i + 3)⟩]) (h2 : run productsCode jumpTargets cutsW (atS (i + 3)).i (atS (i + 3)).S = some [⟨[], S2, .call addScalarSym (i + 3 + 3)⟩])
    (h3 : run productsCode jumpTargets cutsW (atS (i + 3 + 3)).i (atS (i + 3 + 3)).S = some [⟨[], S3, .call addScalarSym (i + 3 + 3 + 3)⟩]) (ok0 : PathLeaf K0 8 [] turnL = true) (ok1 : firstOk t K1 = true)
    (ok : nextOk 1 S1 = true ∧ nextOk 2 S2 = true ∧ nextOk 3 S3 = true) (hpc : st.pc = Host.addrOf (k + (atK t).i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + (i + 3 + 3 + 3)) → Path' turnL hold h0 lines (depth m0) l1 l2 σ'' pv' (observedAll sp (row Tb)) (bytes ++ (row Tb).flatMap E.toBytes) st'.data →
      reg st'.data .rbx = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [firstOk, Bool.and_eq_true, decide_eq_true_eq] at ok1
  obtain ⟨⟨o1, ⟨o2, o3⟩, o4⟩, o5⟩ := ok1
  have hx : (row Tb).length = 4 := rfl
  let vs : List (BitVec 64) := [p, BitVec.ofNat 64 4, reg m0 .rdx, 0] ++ (List.range 12).map fun j ↦ lwk (j % 3) ((row Tb).getD (j / 3) 0)
  have hvs : ∀ j < 12, ghosts m0 vs (22 + j) = lwk (j % 3) ((row Tb).getD (j / 3) 0) := fun j hj ↦ by interval_cases j <;> rfl
  have hrs : (atK t).regions (ghosts m0 vs) = frameReg m0 :: [(p, 96)] := rfl
  have b1 : ((atK t).envAt k (ghosts m0 vs) st.data).base 1 = p := base_at (i := 0) hrs rfl
  have w1 := hrow.ptr
  have w2 := hrow.len
  rw [show 1808 + 104 * t + 8 = 1816 + 104 * t by omega] at w1
  rw [show 1808 + 104 * t + 16 = 1824 + 104 * t by omega] at w2
  refine P.run H (psIn g m0) hp hK hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hrow.seen) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (bounds_ok H hrs (bs := [(672, 32), (704, 32), (736, 32)]) (by decide)) ⟨trivial, by rw [← hi]; rfl, trivial⟩ hs
    ⟨⟨8, [], depth m0, ok0, by omega, fun st1 hl _ _ _ _ ↦ absurd hl.2.1.1 ?_⟩, ⟨0, [(672, 768)], depth m0 + 8, o1, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · rw [List.mem_singleton.mp hp']
    exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
  · rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact frame_in H hrs (.of hps rfl)
      · refine frame_in H hrs (.of w1 (congrArg BitVec.toNat ?_))
        show Env.base _ 1 + BitVec.ofInt 64 0 = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact frame_in H hrs (.ofNat w2)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      rw [b1]
      have := hrow.words (j / 3) (by omega) (j % 3) (Nat.mod_lt _ (by decide))
      rw [show 24 * (j / 3) + 8 * (j % 3) = 8 * j by omega, ← hvs j hj] at this
      exact this
  · rcases hc0 with rfl | rfl
    · show ¬ ((CmpOp.ult.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 3) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 3)) = true)
      decide
    · show ¬ (CmpOp.ult.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 4) = true)
      decide
  have hes : EsAt st1.data.dmem (gf m0 672) (row Tb) := frame_es H (by rw [hx]; decide) fun e he l hl' ↦ by
    have := List.all_eq_true.mp o5 (3 * e + l) (List.mem_range.mpr (by omega))
    have := tmpl_word H hrs hl this
    rw [show 672 + 8 * (3 * e + l) = 672 + (24 * e + 8 * l) by omega] at this
    have h9 := hvs (3 * e + l) (by omega)
    rw [show (3 * e + l) % 3 = l by omega, show (3 * e + l) / 3 = e by omega] at h9
    exact (congrArg BitVec.toNat h9) ▸ this
  have hone : BytesAt st1.data.dmem (gf m0 672) ((row Tb).getD 0 0).toBytes := by
    have := (Round.es_one hes (show 0 < (row Tb).length by omega)).2
    have t : BytesAt st1.data.dmem (gf m0 672) (row Tb)[0].toBytes := by simpa using this
    exact t
  have b24 : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  simp only [List.length_append] at hlen
  refine P1.send H (psIn g m0) hadd hSx Rc hrc hl.2.2.1 (tmpl_reg hl o3) ((tmpl_reg hl o4).trans (frame_ptr H hrs _)) (by decide) hone (by simp only [List.length_append]; omega) hs1 stop
    fun st2 σ2 pv2 hpc2 P2 f2 r2 hs2 ↦ ?_
  refine next_send H hp hadd hSx Rc hrc stop hx (e := 1) (by decide) P2 (Ag.es hes (f2.ag rfl (by rw [hx]; decide))) ((r2 .rbx rfl).trans (tmpl_reg hl o2)) (by simp only [List.length_append, b24]; omega) h1 ok.1 (hpc2.trans hl.2.2.2) hs2
    fun st3 σ3 pv3 hpc3 P3 e3 r3 hs3 ↦ ?_
  refine next_send H hp hadd hSx Rc hrc stop hx (e := 2) (by decide) P3 e3 r3 (by simp only [List.length_append, b24]; omega) h2 ok.2.1 hpc3 hs3 fun st4 σ4 pv4 hpc4 P4 e4 r4 hs4 ↦ ?_
  refine next_send H hp hadd hSx Rc hrc stop hx (e := 3) (by decide) P4 e4 r4 (by simp only [List.length_append, b24]; omega) h3 ok.2.2 hpc4 hs4 fun st5 σ5 pv5 hpc5 P5 e5 r5 hs5 ↦ ?_
  refine cont st5 σ5 pv5 hpc5 ?_ r5 hs5
  have e1 : bytes ++ (row Tb).flatMap E.toBytes = bytes ++ ((row Tb).getD 0 0).toBytes ++ ((row Tb).getD 1 0).toBytes ++ ((row Tb).getD 2 0).toBytes ++ ((row Tb).getD 3 0).toBytes := by
    simp only [row, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  rw [e1]
  exact P5

/-- **The twelve children are sent** (2689 to 2762). -/
public theorem send_rows {p : Fin 3 → BitVec 64} {Tb : Fin 3 → Array E} (P : Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data)
    (hrow : ∀ t : Fin 3, ∀ (st' : MachineState) σ'' pv' sp' bytes', Path' turnL hold h0 lines (depth m0) l1 l2 σ'' pv' sp' bytes' st'.data → RowAt S m0 (1808 + 104 * t.val) (p t) (Tb t) st'.data ∧ FW m0 st'.data 64 (reg m0 .rdx).toNat)
    (hlen : (g.ps.proof ++ bytes).length + 288 < 2 ^ 61) (hpc : st.pc = Host.addrOf (k + 2689)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + 2762) → Path' turnL hold h0 lines (depth m0) l1 l2 σ'' pv' (observedAll sp (kids Tb)) (bytes ++ (kids Tb).flatMap E.toBytes) st'.data →
      reg st'.data .rbx = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have r96 : ∀ T : Array E, ((row T).flatMap E.toBytes).length = 96 := fun T ↦ by
    have b24 : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
    simp only [row, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, b24]
  simp only [List.length_append] at hlen
  have a := hrow 0 _ _ _ _ _ P
  refine send_row H hp hadd hSx Rc hrc stop (t := 0) P a.1 a.2 (by simp only [List.length_append]; omega) (.inl rfl) wK0 rfl wS2705 wS2708 wS2711 (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hpc hs
    fun st1 σ1 pv1 hpc1 P1 _ hs1 ↦ ?_
  have a := hrow 1 _ _ _ _ _ P1
  refine send_row H hp hadd hSx Rc hrc stop (t := 1) P1 a.1 a.2 (by simp only [List.length_append, r96]; omega) (.inr rfl) wK1 rfl wS2729 wS2732 wS2735 (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hpc1 hs1
    fun st2 σ2 pv2 hpc2 P2 _ hs2 ↦ ?_
  have a := hrow 2 _ _ _ _ _ P2
  refine send_row H hp hadd hSx Rc hrc stop (t := 2) P2 a.1 a.2 (by simp only [List.length_append, r96]; omega) (.inr rfl) wK2 rfl wS2753 wS2756 wS2759 (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ hpc2 hs2
    fun st3 σ3 pv3 hpc3 P3 r3 hs3 ↦ ?_
  refine cont st3 σ3 pv3 hpc3 ?_ r3 hs3
  unfold kids
  rw [observedAll_append, observedAll_append, List.flatMap_append, List.flatMap_append, ← List.append_assoc, ← List.append_assoc]
  exact P3

end

end

#guard_axioms send_rows

end ProverAsm.Bus.X64.Products.Children
