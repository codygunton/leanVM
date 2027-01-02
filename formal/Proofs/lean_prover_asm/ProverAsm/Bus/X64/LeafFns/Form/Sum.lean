module

public import ProverAsm.Bus.X64.LeafFns.Form.Prod
import all ProverAsm.Bus.X64.LeafFns.Form.Cuts
import ProverAsm.Contract.Prove.ImageTransform
import ProverX64V3Clmul.Shim.Start.Callees.RHintVecDrop
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: the loop over a `Sum`'s coordinates

- `child_pre`: the precondition of the call on coordinate `j`;
- `loop`, `sum_arm`: to the end of the function, by the contract of the calls on lower coordinates (`Rec`).
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo blks vblk inRegions_nil inRegions_append null_test)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm accumulateForm accumulateAtom)
open ProverAsm.Bus.X64.Balance (toLC coordAt_toLC)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize)
open ProverAsm.Bus.X64.LeafFns.Push (Given off_stack off_off inputs_of_needed buf_mem mem_buf gC_at)
open ProverAsm.Bus.X64.LeafFns.Add (ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafAccumulateForm

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The calls on coordinates lower than `n`.** -/
def Rec [Host] (Stp : MachineState → Prop) (rt : Runtime) (S n : Nat) : Prop :=
  ∀ (c : Coord), coordHeight c < n → ∀ w base f pp cap inputs σ m, AccumulatePre rt S σ c w base f pp cap inputs m → AccumulateFit (reg m .rdi) base c f →
    ∀ h, FormAt m.dmem (reg m .rcx) h pp cap f → Eventually (step1 Host.exe)
      (Done Stp rt (S + 80 * coordHeight c) σ m h pp cap (accumulateForm base c w f)) ⟨m, Kraken.label! accumulateFormLabel⟩

/-- The form after the first `j` coordinates. -/
def acc (base : Nat) (w : E) (cs : List Coord) (f : BusForm) (j : Nat) : BusForm := (cs.take j).foldl (fun f c ↦ accumulateAtom base c w f) f

/-- **The loop's state**: `i` coordinates done, `j` of them counted. -/
structure LoopF (h : Hd) (pp0 : BitVec 64) (cap0 : Nat) (base : Nat) (w : E) (cs : List Coord) (f : BusForm) (p : BitVec 64) (j i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  hd : HdF h pp0 cap0 (acc base w cs f i) g d
  left : g 20 = BitVec.ofNat 64 (32 * (cs.length - j))
  ptr : g 21 = off p (32 * i)

end

public section

/-! ## The model -/

theorem atom_form {base n : Nat} {c : Coord} (hc : AtomFit base n c) (w : E) (f : BusForm) : accumulateForm base c w f = accumulateAtom base c w f := by
  cases c <;> first | rfl | exact hc.elim

theorem atom_height {base n : Nat} {c : Coord} (hc : AtomFit base n c) : coordHeight c = 0 ∧ atoms c = 1 ∧ CoordFit base n c := by
  cases c <;> first | exact ⟨rfl, rfl, hc⟩ | exact hc.elim

theorem atom_sizes (base : Nat) (c : Coord) (w : E) (f : BusForm) : (accumulateAtom base c w f).coeffs.size = f.coeffs.size ∧
    (accumulateAtom base c w f).prods.length ≤ f.prods.length + 1 := by
  cases c <;> simp [accumulateAtom]

theorem acc_sizes (base : Nat) (w : E) : ∀ (cs : List Coord) (f : BusForm) (j : Nat), (acc base w cs f j).coeffs.size = f.coeffs.size ∧
    (acc base w cs f j).prods.length ≤ f.prods.length + j
  | [], f, j => by unfold acc; rw [List.take_nil]; exact ⟨rfl, Nat.le_add_right _ _⟩
  | c :: cs, f, 0 => ⟨rfl, Nat.le_refl _⟩
  | c :: cs, f, j + 1 => by
    have h1 := acc_sizes base w cs (accumulateAtom base c w f) j
    have h2 := atom_sizes base c w f
    exact ⟨h1.1.trans h2.1, by
      show (acc base w cs (accumulateAtom base c w f) j).prods.length ≤ _
      omega⟩

theorem acc_succ {base : Nat} {w : E} {cs : List Coord} {f : BusForm} {j : Nat} (hj : j < cs.length) : acc base w cs f (j + 1) = accumulateAtom base cs[j] w (acc base w cs f j) := by
  unfold acc
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

theorem heights_zero {base n : Nat} : ∀ {cs : List Coord}, (∀ c ∈ cs, AtomFit base n c) → coordHeights cs = 0
  | [], _ => rfl
  | c :: cs, h => by
    show max (coordHeight c) (coordHeights cs) = 0
    rw [(atom_height (h c (.head _))).1, heights_zero fun c hc ↦ h c (.tail _ hc)]
    rfl

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sf k : Nat} {σ σ1 : RtState} {m d : MachineData} {gv r0 : List Blk}
  {cs : List Coord} {w : E} {base : Nat} {f f' : BusForm} {h : Hd} {pp p : BitVec 64} {cap j : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {t : Nat}

/-! ## The precondition -/

theorem given (hpre : AccumulatePre rt S σ (.sum cs) w base f pp cap inputs m) (F : Fy (pa rt Sf σ m gv r0) inputs) :
    ∀ b ∈ [(reg m .rcx, 72), (reg m .rsi, 24)] ++ accumulateRodata, Given (pa rt Sf σ m gv r0) b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨h1, -⟩, h3, -⟩, -⟩ := hpre
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨g1, -, g3⟩ := h1 b (List.mem_append_left _ (List.mem_append_left _ hb))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨Nat.succ_pos _, g1.1, g3, fun a ha ↦ (F.ok.wl a ⟨(reg m .rcx, 72), .head _, ha⟩).2.imp_right (·.1)⟩
    · exact ⟨Nat.succ_pos _, g1.1, g3, fun a ha ↦ ⟨(F.w a ha).2.1, (F.w a ha).2.2.2⟩⟩
  · obtain ⟨g1, -, g3⟩ := h3 b hb
    refine ⟨?_, g1.1, g3, fun a ha ↦ ⟨(F.ro b hb a ha).2.1, (F.ro b hb a ha).2.2.2⟩⟩
    simp only [accumulateRodata, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Nat.succ_pos _

/-- **The precondition of the call on coordinate `j`.** -/
theorem child_pre (hpre : AccumulatePre rt S σ (.sum cs) w base f pp cap inputs m) (F : Fy (pa rt Sf σ m gv r0) inputs) (hj : j < cs.length)
    {P : DataMem → Prop} (H : HeldO (pa rt Sf σ m gv r0) (blF h g) [] P σ1 d) (hsp : rspOf d = (pa rt Sf σ m gv r0).base) (hSc : S + 80 * coordHeight cs[j] + 80 ≤ Sf)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat)
    (rdi : reg d .rdi = off p (32 * j)) (rsi : reg d .rsi = reg m .rsi) (rdx : reg d .rdx = reg m .rdx) (rcx : reg d .rcx = reg m .rcx)
    (hF : FormAt d.dmem (reg m .rcx) h (g 40) (g 30).toNat f') :
    AccumulatePre rt S σ1 cs[j] w base f' (g 40) (g 30).toNat (fun a ↦ inputs a ∧ (m.dmem.get? a).isSome) d := by
  have G := given hpre F
  have C := F.ok
  obtain ⟨-, -, -, hin, hw, hbase, -, -, -, -, -, -, htab, hjt, ⟨⟨-, h2⟩, h3, h4⟩, -⟩ := hpre
  have same : ∀ {a}, Push.RO (pa rt Sf σ m gv r0) a → d.dmem.get? a = m.dmem.get? a := fun hr ↦ H.same hr.2.1 hr.2.2.1
  have crd : ∀ d' : DataMem, (∀ a, inputs a ∧ (m.dmem.get? a).isSome → d'.get? a = d.dmem.get? a) → Balance.CoordAt d' (off p (32 * j)) cs[j] := fun d' hd' ↦
    child_coord hin hp (fun q hq hs ↦ (hd' q ⟨hq, hs⟩).trans (same (F.c q hq hs))) hj
  have own : ∀ {a}, ¬ (pa rt Sf σ m gv r0).Src a → ¬ σ1.own a := fun hn ho ↦ hn (H.own ho)
  have blk : ∀ b ∈ blF h g, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ GotApart b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (pa rt Sf σ m gv r0).Src a ∧ ¬ σ1.own a := fun b hb ↦ by
    have hl := H.apart.2.2 b (H.block hb)
    exact ⟨hl.2.2.2.2.1, hl.2.1, fun l hl' i hi hr ↦ (H.block_byte ⟨b, hb, hr⟩).2.2.1 l hl' i hi rfl, fun a ha ↦
      ⟨(H.block_byte ⟨b, hb, ha⟩).2.2.2, (H.block_byte ⟨b, hb, ha⟩).2.1⟩⟩
  have gob : ∀ {b}, Given (pa rt Sf σ m gv r0) b → OffStack d (S + 80 * coordHeight cs[j]) b.1 b.2 ∧ (∀ i < b.2, ¬ σ1.own (off b.1 i)) ∧ GotApart b.1 b.2 := fun {b} q ↦
    ⟨off_stack C hsp hSc q.pos q.nw fun a ha ↦ (q.byte a ha).2, fun i hi ↦ own (q.byte _ (inRange_base hi)).1, q.got⟩
  have apb : ∀ {b}, Given (pa rt Sf σ m gv r0) b → ∀ b' ∈ blF h g, Apart b.1 b.2 b'.1 b'.2 := fun {b} q b' hb' ↦ by
    obtain ⟨b0, b1, -, b3⟩ := blk b' hb'
    exact apart_of_disjoint q.nw b1 q.pos b0 fun a h1 h2 ↦ (q.byte a h1).1 (b3 a h2).1
  have rok : ∀ r ∈ accumulateRodata, ∀ i < r.2, d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
    same (F.ro r hr _ (inRange_base hi))
  have live : ∀ {q : BitVec 64} {s c : Nat}, (∀ b ∈ vblk q s c, b ∈ blF h g) → c = 0 ∨ (q, s * c) ∈ σ1.live := fun {q s c} hb ↦ by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exact .inl h0
    · exact .inr (H.block (hb _ (by rw [vblk_pos h0]; exact List.mem_singleton_self _)))
  have hpw : (blF h g).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp ((H.live.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp H.apart.2.1)).1
  have hcw := hF.cp_word
  have hsz := hF.hd.size
  refine ⟨.of (by rw [hsp]; exact C.al) H.df, H.rtPre C hsp hSc, by rw [rdi]; exact crd _ fun _ _ ↦ rfl, by rw [rdi]; exact crd, ?_, by rw [rdx]; exact hbase,
    by rw [rcx]; exact hF.bus, by rw [rcx]; exact hF.w4, by rw [rcx]; exact hF.w3, live fun b hb ↦ List.mem_append_left _ hb, hF.buf.lt,
    by rw [rcx, hcw, hsz]; exact live fun b hb ↦ List.mem_append_right _ hb, ⟨fun i hi ↦ ?_, htab.2⟩, ?_, ?_, fun a ⟨ha, hs⟩ ↦ ?_⟩
  · rw [rsi]
    intro i hi
    exact (same (F.w (reg m .rsi + BitVec.ofNat 64 i) (inRange_base (by rw [Push.eBytes_length] at hi; exact hi)))).trans (hw i hi)
  · exact (rok (addrOf accumulateTable.1, 16) (.head _) i hi).trans (htab.1 i hi)
  · exact ProverX64V3Clmul.Shim.Start.RHintVecDrop.relJt_congr (fun i hi ↦ rok (jumpTableRegion accumulateFormJT accumulateFormArms) (.tail _ (.head _)) i hi) hjt
  · rw [rcx, rsi, hcw, hsz, List.append_assoc]
    rw [List.append_assoc] at h2
    show RegionsRo σ1 d _ ([(reg m .rcx, 72), (reg m .rsi, 24)] ++ blF h g) _
    refine ⟨⟨fun b hb ↦ ?_, ?_⟩, fun b hb ↦ gob (G b (List.mem_append_right _ hb)), fun t ht b hb ↦ ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact gob (G b (List.mem_append_left _ hb))
      · obtain ⟨b0, b1, b2, b3⟩ := blk b hb
        exact ⟨off_stack C hsp hSc b0 b1 fun a ha hs ↦ (C.stack_byte hs).2.1 (b3 a ha).1, fun i hi ↦ (b3 _ (inRange_base hi)).2, b2⟩
    · exact List.pairwise_append.mpr ⟨(List.pairwise_append.mp h2).1, hpw, fun b hb b' hb' ↦ apb (G b (List.mem_append_left _ hb)) b' hb'⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact h4 t ht b (List.mem_append_left _ (List.mem_append_left _ hb))
      · exact apb (G t (List.mem_append_right _ ht)) b hb
  · obtain ⟨-, a2, a3, a4⟩ := F.c a ha hs
    have nb : ¬ InRegions (blF h g) a := fun hb ↦ a2 (H.block_byte hb).2.2.2
    refine ⟨own a2, fun hs ↦ a4 (C.callee_stack hsp hSc hs), ?_, fun hb ↦ nb (inRegions_append.mpr (.inl (buf_mem hb))), ?_⟩
    · rw [rcx]
      exact fun hr ↦ a3 (.inr ⟨(reg m .rcx, 72), .head _, hr⟩)
    · rw [rcx, hcw, hsz]
      exact fun hb ↦ nb (inRegions_append.mpr (.inr (buf_mem hb)))

/-! ## The loop -/

/-- **The call on coordinate `j`.** -/
theorem call_child (hpre : AccumulatePre rt S σ (.sum cs) w base f pp cap inputs m) (F : Fy (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs)
    (hrec : Rec Stp rt S (coordHeight (.sum cs))) (hSf : S + 80 * coordHeight (.sum cs) ≤ Sf) (hfit : AccumulateFit (reg m .rdi) base (.sum cs) f) (hj : j < cs.length)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat) (hnw : NoWrap p (32 * cs.length)) (hpl : Placed code k)
    (hA : AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] head (blF h) (LoopF h pp cap base w cs f p j j) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] next (blF h) (LoopF h pp cap base w cs f p j (j + 1)) g' st2) ∨
      Stp st2) st := by
  have C := F.ok
  have hatom : ∀ c ∈ cs, AtomFit base f.coeffs.size c := hfit.2.1
  have hcj := hatom cs[j] (List.getElem_mem hj)
  obtain ⟨hz0, hat, hcf⟩ := atom_height hcj
  have hlt : coordHeight cs[j] < coordHeight (.sum cs) := by rw [hz0]; exact Nat.succ_pos _
  have hSc : S + 80 * coordHeight cs[j] + 80 ≤ Sf := by omega
  have hsz := acc_sizes base w cs f j
  have hnw' : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
  have ep : (off p (32 * j)).toNat = p.toNat + 32 * j := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine At2.walk hpl hA (cuts := cuts) (jt := J) wH ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨⟨k1, k2, k3, k4⟩, k6⟩ := rgH
  obtain ⟨-, hb1, hb2, -⟩ := regs_at hA
  have b1 : (head.envAt k g st.data).base 1 = reg m .rcx := Env.base_eq hb1
  have b2 : (head.envAt k g st.data).base 2 = reg m .rsi := Env.base_eq hb2
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have rcx : reg st1.data .rcx = reg m .rcx := (reg_ptr hm 0 k4 b1).trans (hz _)
  have rsi : reg st1.data .rsi = reg m .rsi := (reg_ptr hm 0 k2 b2).trans (hz _)
  have rdi : reg st1.data .rdi = g 21 := hm.regs .rdi _ k1
  have rdx : reg st1.data .rdx = reg m .rdx := (hm.regs .rdx _ k3).trans (hA.fixed.regs .rdx)
  have hfj : AccumulateFit (off p (32 * j)) base cs[j] (acc base w cs f j) := ⟨by
      show (off p (32 * j)).toNat + 32 ≤ 2 ^ 64
      omega, by rw [hsz.1]; exact hcf, by
      have : f.prods.length + cs.length ≤ 2 ^ 51 := hfit.2.2
      rw [hat]
      omega⟩
  have hform : ∀ {σ1}, HeldO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) (blF h g) (blks 6 head g) (LoopF h pp cap base w cs f p j j g) σ1 st1.data →
      LoopF h pp cap base w cs f p j j g st1.data.dmem ∧ FormAt st1.data.dmem (reg m .rcx) h (g 40) (g 30).toNat (acc base w cs f j) := fun H ↦ by
    have hH := H.box _ fun _ _ _ ↦ rfl
    exact ⟨hH, form_mem hA hm k6 hH.hd⟩
  refine AtO.call (B := next) (Sc := S + 80 * coordHeight cs[j]) (rest := []) (bl' := blF h) (P' := LoopF h pp cap base w cs f p j (j + 1))
    (σs := σC) (res := []) (resM := resA) (lim := [(0, 0, 80)]) (clim := clA) (Stp := Stp) C hA hm hpc
    (Pre := fun σ1 m1 ↦ AccumulatePre rt S σ1 cs[j] w base (acc base w cs f j) (g 40) (g 30).toNat (fun a ↦ inputs a ∧ (m.dmem.get? a).isSome) m1 ∧
      reg m1 .rdi = off p (32 * j) ∧ reg m1 .rcx = reg m .rcx ∧ FormAt m1.dmem (reg m .rcx) h (g 40) (g 30).toNat (acc base w cs f j))
    (Post := fun σ1 m1 m2 ↦ Did rt (S + 80 * coordHeight cs[j]) σ1 h (g 40) (g 30).toNat (accumulateForm base cs[j] w (acc base w cs f j)) m1 m2)
    (fun σ1 m1 ⟨q1, q2, q3, q4⟩ ↦ hrec cs[j] hlt w base _ _ _ _ σ1 m1 q1 (by rw [q2]; exact hfj) h (by rw [q3]; exact q4)) okH ckH hSc
    (fun a h ↦ h) (fun σ1 H _ hsp ↦ ?_) fun σ1 d2 H hsp ⟨σ2, came, E, pp', cap', hcm, hF, hsm⟩ ↦ ?_
  · obtain ⟨hH, hF⟩ := hform H
    have e21 := rdi.trans hH.ptr
    exact ⟨child_pre hpre F hj H hsp hSc hp e21 rsi rdx rcx hF, e21, rcx, hF⟩
  · obtain ⟨hH, hF0⟩ := hform H
    rw [rcx] at hF
    have hr : accumulateForm base cs[j] w (acc base w cs f j) = acc base w cs f (j + 1) := (atom_form hcj w _).trans (acc_succ hj).symm
    rw [hr] at hF
    have zz : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hct : (BitVec.ofNat 64 cap').toNat = cap' := ofNat_toNat_lt (by have := hF.buf.lt; omega)
    generalize hg' : gC σC [] resA (head.envAt k g st.data) d2 = g'
    have g60 : g' 60 = BitVec.ofNat 64 h.cc := by rw [← hg']; exact gC_at (r := 1) (o := 0) rfl b1 (by rw [hz]; exact hF.w0)
    have g61 : g' 61 = h.cp := by rw [← hg']; exact (gC_at (r := 1) (o := 8) rfl b1 hF.w1).trans (zz _)
    have g62 : g' 62 = BitVec.ofNat 64 h.n := by rw [← hg']; exact gC_at (r := 1) (o := 16) rfl b1 hF.w2
    have g30 : g' 30 = BitVec.ofNat 64 cap' := by rw [← hg']; exact gC_at (r := 1) (o := 24) rfl b1 hF.w3
    have g40 : g' 40 = pp' := by rw [← hg']; exact (gC_at (r := 1) (o := 32) rfl b1 hF.w4).trans (zz _)
    have g33 : g' 33 = BitVec.ofNat 64 (acc base w cs f (j + 1)).prods.length := by rw [← hg']; exact gC_at (r := 1) (o := 40) rfl b1 hF.w5
    have hkk : ∀ l < 3, UsizeAt d2.dmem (off (reg m .rcx) (48 + 8 * l)) (limbW (acc base w cs f (j + 1)).constant l) := fun l hl ↦ by
      have := e_usize hF.k hl
      rwa [off_off] at this
    have gk : ∀ l < 3, g' (53 + l) = BitVec.ofNat 64 (limbW (acc base w cs f (j + 1)).constant l) := fun l hl ↦ by
      rw [← hg']
      interval_cases l
      · exact gC_at (r := 1) (o := 48) rfl b1 (hkk 0 (by decide))
      · exact gC_at (r := 1) (o := 56) rfl b1 (hkk 1 (by decide))
      · exact gC_at (r := 1) (o := 64) rfl b1 (hkk 2 (by decide))
    have g20 : g' 20 = g 20 := by rw [← hg']; rfl
    have g21 : g' 21 = off p (32 * (j + 1)) := by
      rw [← hg']
      show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 32) = _
      rw [add_eq, hH.ptr, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have hbl : blF h g' = vblk pp' 40 cap' ++ vblk h.cp 24 h.n := by unfold blF; rw [g30, g40, hct]
    refine ⟨σ2, _, _, ⟨E.frame.mono (fun a hx ↦ hx.imp_right fun hx ↦ ?_) fun _ h ↦ h, E.saved, E.df, E.hole, E.live, E.new⟩, by rw [List.append_nil]; exact .rfl,
      by rw [hbl, List.append_nil, hcm], fun _ d' hd' ↦ ⟨HdF.keep (d := d2.dmem) ⟨hF.hd, by rw [g30, g40, hct]; exact hF.buf, g60, g61, g62, g33, gk, hF.es, by rw [g40]; exact hF.prs, ?_⟩
        fun a hx ↦ hd' a hx inRegions_nil, g20.trans hH.left, g21⟩⟩
    · obtain ⟨b, hb, ha⟩ := hx
      obtain rfl := List.mem_singleton.mp hb
      rw [rcx] at ha
      have hn : (reg m .rcx).toNat + 72 ≤ 2 ^ 64 := hA.wf.noWrap 1 _ _ hb1
      have ha := (NativeRustcX64.Sym.inRange_iff hn).mp ha
      exact ⟨(1, 0, 72), .head _, _, _, hb1, by simp only; omega, by simp only; omega⟩
    · rw [g30, g40, hct]
      intro e
      have q := hH.hd.same (hsm e).2
      exact ⟨(hsm e).1.trans q.1, q.2⟩

/-- **The loop**, from coordinate `j`. -/
theorem loop (hpre : AccumulatePre rt S σ (.sum cs) w base f pp cap inputs m) (F : Fy (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs)
    (hrec : Rec Stp rt S (coordHeight (.sum cs))) (hSf : S + 80 * coordHeight (.sum cs) ≤ Sf) (hfit : AccumulateFit (reg m .rdi) base (.sum cs) f)
    (hp : UsizeAt m.dmem (off (reg m .rdi) 16) p.toNat) (hnw : NoWrap p (32 * cs.length)) (hpl : Placed code k) :
    ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), cs.length - j = n → j < cs.length →
      AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] head (blF h) (LoopF h pp cap base w cs f p j j) g st →
      Eventually (step1 Host.exe) (Done Stp rt Sf σ m h pp cap (accumulateForm base (.sum cs) w f)) st
  | 0, j, _, _, e, hj, _ => absurd hj (by omega)
  | n + 1, j, g, st, e, hj, hA => by
    refine Eventually.bind (call_child hpre F hrec hSf hfit hj hp hnw hpl hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hB⟩ | h1
    swap
    · exact .done _ (.inr h1)
    have hn : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
    have hk := ck6
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨-, k3⟩, k4⟩ := hk
    have hL := now hB
    have hd : dec.eval (next.envAt k g1 st1.data) = BitVec.ofNat 64 (32 * (cs.length - (j + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g1 20) = _
      rw [add_eq, hL.left]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hz : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 dec (.lit 0))).eval (next.envAt k g1 st1.data) = b → (j + 1 = cs.length ↔ b = false) := fun {b} h ↦ by
      have h3 := cmp_iff (neg_eval h)
      rw [hd, show (Sym.lit 0).eval (next.envAt k g1 st1.data) = BitVec.ofNat 64 0 from rfl] at h3
      rw [show (b = false) ↔ (!b) = true by cases b <;> simp, ← h3]
      constructor
      · intro e; rw [← e]; simp
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
    refine At2.walk hpl hB (cuts := cuts) (jt := J) wN ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have hne : j + 1 ≠ cs.length := fun e ↦ nomatch (hz hc.1).mp e
      obtain ⟨g2, hD⟩ := quiet next head (P' := LoopF h pp cap base w cs f p (j + 1) (j + 1)) F.ok hB hm hpc k3 rfl rfl (gOf_keep (by decide)) fun d hx ↦
        ⟨hx.hd.congr (gOf_keep (by decide)), hd, hx.ptr⟩
      exact loop hpre F hrec hSf hfit hp hnw hpl n (j + 1) g2 st2 (by omega) (by omega) hD
    · have he : j + 1 = cs.length := (hz hc.1).mpr rfl
      obtain ⟨g2, hD⟩ := quiet next (done 6) (P' := HdF h pp cap (acc base w cs f (j + 1))) F.ok hB hm hpc k4 rfl rfl (gOf_keep (by decide)) fun d hx ↦
        hx.hd.congr (gOf_keep (by decide))
      have := fin (Stp := Stp) hpl F.ok (.inr (.inr (.inr (.inr rfl)))) hD
      rwa [he, show acc base w cs f cs.length = accumulateForm base (.sum cs) w f by unfold acc; rw [List.take_length]; rfl] at this

/-- **`Sum`'s arm.** -/
theorem sum_arm (hpre : AccumulatePre rt S σ (.sum cs) w base f pp cap inputs m) (F : Fy (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs)
    (hrec : Rec Stp rt S (coordHeight (.sum cs))) (hSf : S + 80 * coordHeight (.sum cs) ≤ Sf) (hfit : AccumulateFit (reg m .rdi) base (.sum cs) f) (hpl : Placed code k)
    (hA : AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm 6) (blF h) (HdF h pp cap f) g st) :
    Eventually (step1 Host.exe) (Done Stp rt Sf σ m h pp cap (accumulateForm base (.sum cs) w f)) st := by
  have hin := hpre.2.2.2.1
  have hc := hpre.2.2.1
  have hc' := coordAt_toLC (.sum cs) hc
  obtain ⟨-, p, ⟨cp, v0, v1, v2, -⟩, hnw, -⟩ := hc
  rw [off_off] at v1 v2
  have hn : p.toNat + 32 * cs.length ≤ 2 ^ 64 := hnw
  have hk := ck6
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, -⟩, -⟩ := hk
  have keep : ∀ {o v}, o + 8 ≤ 32 → UsizeAt m.dmem (off (reg m .rdi) o) v → UsizeAt st.data.dmem (off (reg m .rdi) o) v := fun {o v} ho hu ↦ by
    obtain ⟨-, σ1, H⟩ := hA.p
    refine ⟨hu.1, fun i hi ↦ ?_⟩
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have hr := F.c (off (reg m .rdi) o + BitVec.ofNat 64 i) (inputs_of_needed (fun d hd ↦ coordAt_toLC (.sum cs) (hin d hd)) fun d hd ↦ by
      rw [off, addr_add]
      exact Push.TCoordAt.mapped hd (o + i) (by show _ < 32; omega)) (by
      rw [off, addr_add]
      exact Push.TCoordAt.mapped hc' (o + i) (by show _ < 32; omega))
    exact (H.same hr.2.1 hr.2.2.1).trans (hu.2 i hi)
  have b3 : ((arm 6).envAt k g st.data).base 3 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have l24 : (Sym.load 3 24 8).eval ((arm 6).envAt k g st.data) = BitVec.ofNat 64 cs.length := load_usize (by rw [b3]; exact keep (by decide) v2)
  have l16 : (Sym.load 3 16 8).eval ((arm 6).envAt k g st.data) = p := (load_usize (by rw [b3]; exact keep (by decide) v1)).trans (by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hz : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 24 8) (.load 3 24 8)) (.lit 0)).eval ((arm 6).envAt k g st.data) = b →
      (cs.length = 0 ↔ b = true) := fun {b} h ↦ by
    rw [← null_test _ h, l24]
    constructor
    · intro e; rw [e]; rfl
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      omega
  refine At2.walk hpl hA (cuts := cuts) (jt := J) w6 ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have he : cs = [] := List.length_eq_zero_iff.mp ((hz hc.1).mpr rfl)
    obtain ⟨g2, hD⟩ := quiet (arm 6) (done 6) (P' := HdF h pp cap f) F.ok hA hm hpc k1 rfl rfl (gOf_keep (by decide)) fun d hx ↦ hx.congr (gOf_keep (by decide))
    subst he
    exact fin hpl F.ok (.inr (.inr (.inr (.inr rfl)))) hD
  · have he : cs.length ≠ 0 := fun e ↦ nomatch (hz hc.1).mp e
    obtain ⟨g2, hD⟩ := quiet (arm 6) head (P' := LoopF h pp cap base w cs f p 0 0) F.ok hA hm hpc k2 rfl rfl (gOf_keep (by decide)) fun d hx ↦
      ⟨hx.congr (gOf_keep (by decide)), by
        show BinOp.apply .shl .W64 ((Sym.load 3 24 8).eval _) (BitVec.ofNat 64 5) = _
        rw [l24, Mul.shl64 _ (by decide), Nat.sub_zero]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega, by
        show (Sym.load 3 16 8).eval _ = _
        rw [l16]
        exact (BitVec.add_zero _).symm⟩
    exact loop hpre F hrec hSf hfit v1 hnw hpl _ 0 g2 st2 rfl (by omega) hD

end

#guard_axioms sum_arm

end ProverAsm.Bus.X64.LeafFns.Form
