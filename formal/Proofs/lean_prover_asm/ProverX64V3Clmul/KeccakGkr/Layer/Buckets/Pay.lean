module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayVal
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Ev
import ProverAsm.Heavy

/-!
# The payloads' loop on the machine (x86-64)

From `.LProverPartClosure1_14` (directive `128`) to the loop's end (`493`): five rows of `64` slices of five positions. `pay_stage`: the payloads' block then holds
`payloadsLoop`'s payloads.

- `Cst`: what stays over the whole loop; `PayAt`: the payloads in memory.
- `pos_step`, `emb_step`: a slice's positions, and the words of one of them embedded. `prod_step`: one position's products. `slice_step`: a slice.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- The ranges of the frame that a slice writes. -/
def flPay : List (Nat × Nat) := [(32, 64), (96, 224), (448, 512), (672, 704), (1048, 1088), (1280, 1920), (7648, 8288)]

/-- What a slice writes: the frame's ranges, and the payloads. -/
def limPay : List (Nat × Nat × Nat) := frl flPay ++ [(1, 0, plBytes)]

/-- The masks in the frame. -/
def masks : List (Nat × BitVec 64) := (List.range 4).flatMap fun j ↦ [(7584 + 8 * j, 0xff00ff00ff00ff00#64), (7616 + 8 * j, 0x00ff00ff00ff00ff#64)]

/-- **The block** at `bk`, `12800` words `Bw`, which the body only reads. -/
structure BlkAt [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (bk : BitVec 64) (Bw : ℕ → BitVec 64) : Prop where
  rg : Rg L S' C d0 bk 102400
  w : ∀ j < 12800, wordAt d0 (bk + BitVec.ofNat 64 (8 * j)) = Bw j

/-- **The payloads in memory.** -/
def PayAt (L : Lay) (P : ℕ → Part) (d : DataMem) : Prop := ∀ p < 1600, ∀ i < 24, L.w d 1 (192 * p + 8 * i) = BitVec.ofNat 64 (P p i)

/-- The registers that the payloads' loop keeps. -/
structure PayR (L : Lay) (bk rb : BitVec 64) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = bk
  r14 : reg m .r14 = BitVec.ofNat 64 1

/-- A row's slices on the payloads. -/
def rowF (Bw : ℕ → BitVec 64) (r : ℕ) (pl : ℕ → Part) : ℕ → Part :=
  (List.range 64).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep Bw r z) pl) pl

/-- The words of position `x`. -/
def psW (Bw : ℕ → BitVec 64) (r z x : ℕ) : ℕ → BitVec 64 := words Bw (rowPositions r z x)

/-- **In a slice**, from memory `d1`: the registers, the five positions, and nothing changed but the ranges `lim`. -/
structure SlI [Host] (lim : List (Nat × Nat × Nat)) (L : Lay) (S' k : Nat) (d0 d1 : DataMem) (bk rb : BitVec 64) (r z i : Nat) (st : MachineState) : Prop where
  at_ : At L S' k d0 i st
  pr : PayR L bk rb st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 (320 * r)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (z + 1)
  pos : ∀ y < 5, L.w st.data.dmem 0 (1048 + 8 * y) = BitVec.ofNat 64 (rowPositions r z y)
  chg : Chg L S' lim d1 st.data.dmem

end

public section

theorem flPay_ok : LimOk (frl flPay) := by
  intro p hp
  simp only [frl, flPay, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem limPay_ok : LimOk limPay := by
  intro p hp
  simp only [limPay, frl, flPay, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 d1 : DataMem} {bk rb : BitVec 64}

omit [Host] in
theorem PayR.keep {m m' : MachineData} (h : PayR L bk rb m) (hk : ∀ g ∈ [Reg64.rbp, .r12, .r13, .r14], reg m' g = reg m g) : PayR L bk rb m' :=
  ⟨(hk _ (by simp)).trans h.rbp, (hk _ (by simp)).trans h.r12, (hk _ (by simp)).trans h.r13, (hk _ (by simp)).trans h.r14⟩

/-- A walk's end is a state of the body. -/
theorem Lf.at {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {st : MachineState} (h : Lf k T L rs ret m lf st) {i : Nat}
    (hs : lf.stop = .at i) (hr : lf.S.reg .rsp = some (.ptr 0 0)) (hdf : m.df = false) (hl : Live L S' d0 m.dmem) {lim : List (Nat × Nat × Nat)}
    (hc : Chg L S' lim m.dmem st.data.dmem) (hk : LimOk lim) : At L S' k d0 i st :=
  ⟨by have := h.ok; rw [hs] at this; exact this, h.rsp hr, h.df.trans hdf, hl.step h.kept hc hk⟩

omit [Host] in
theorem rowPos_lt {r z x : Nat} (hr : r < 5) (hz : z < 64) (hx : x < 5) : rowPositions r z x < 1600 := by unfold rowPositions; omega

variable {B : Body L S' C k d0}

/-- **A slice's positions** (`139 → 151`). -/
theorem pos_step (B : Body L S' C k d0) {r z : Nat} {st : MachineState} (h : At L S' k d0 139 st) (pr : PayR L bk rb st.data)
    (rbx : reg st.data .rbx = BitVec.ofNat 64 (320 * r)) (r15 : reg st.data .r15 = BitVec.ofNat 64 z) {P : MachineState → Prop}
    (cont : ∀ st1, SlI (frl flPay) L S' k d0 st.data.dmem bk rb r z 151 st1 → reg st1.data .rax = BitVec.ofNat 64 14 →
      reg st1.data .rcx = L.F + BitVec.ofNat 64 1048 → Eventually C.tr P st1) : Eventually C.tr P st := by
  have hT : posT.Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine posT.go B.geo B.cs B.code h.live hT (by decide) h.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h))
    (ret := 0) wPos (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; trivial) h.pc fun lf hlf st1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := pos_regs
  have hc : Chg L S' (frl flPay) st.data.dmem st1.data.dmem := hL.chg g6 fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨0, 0, frB, rfl, (0, 1048, 1088), by decide, rfl, by decide, by decide⟩
  have hk : ∀ g ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st1.data g = reg st.data g := fun g hg ↦ hL.reg (g5 g hg)
  refine cont st1 ⟨hL.at rfl g1 h.df h.live hc flPay_ok, pr.keep fun g hg ↦ hk g (List.mem_cons_of_mem _ hg), (hk _ (by simp)).trans rbx, ?_, fun y hy ↦ ?_, hc⟩
    (hL.reg g2) ?_
  · exact (hL.reg g4).trans (Ev.add (Ev.reg r15) (.lit 1))
  · rw [show 1048 + 8 * y = 0 + (1048 + 8 * y) by omega, hL.w (r := 0) (i := 0) (o := 0) (n := frB) rfl (by show _ ≤ 10752; omega), emb_pos y hy]
    unfold posS
    have e : Ev (posT.env L [] st.data 0) (adS (.reg .rbx) (.reg .r15)) (320 * r + z) := Ev.add (Ev.reg rbx) (Ev.reg r15)
    split
    · subst_vars
      exact e.trans (by rw [show 320 * r + z = rowPositions r z 0 by unfold rowPositions; omega])
    · exact (e.add (.lit _)).trans (by rw [show 320 * r + z + 64 * y = rowPositions r z y by unfold rowPositions; omega])
  · exact (hL.reg g3).trans (by
      show (posT.env L [] st.data 0).base 0 + BitVec.ofInt 64 1048 = _
      rw [env_base (x := .pl 0 0 frB) rfl]
      show L.F + 0#64 + 1048#64 = _
      rw [BitVec.add_zero])

/-- **One position's words embedded** (`151 → 151`, `262`). -/
theorem emb_step (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {r z x : Nat} (hr : r < 5) (hz : z < 64) (hx : x < 5)
    {st : MachineState} (h : SlI (frl flPay) L S' k d0 d1 bk rb r z 151 st) (rax : reg st.data .rax = BitVec.ofNat 64 (14 + 16 * x))
    (rcx : reg st.data .rcx = L.F + BitVec.ofNat 64 (1048 + 8 * x)) (hm : Fw L masks d1)
    (he : ∀ y < x, ∀ t < 16, L.w st.data.dmem 0 (7648 + 128 * y + 8 * t) = embW (psW Bw r z y) t) {P : MachineState → Prop}
    (cont : ∀ st1, SlI (frl flPay) L S' k d0 d1 bk rb r z (if x = 4 then 262 else 151) st1 → reg st1.data .rax = BitVec.ofNat 64 (14 + 16 * (x + 1)) →
      reg st1.data .rcx = L.F + BitVec.ofNat 64 (1048 + 8 * (x + 1)) →
      (∀ y < x + 1, ∀ t < 16, L.w st1.data.dmem 0 (7648 + 128 * y + 8 * t) = embW (psW Bw r z y) t) →
      (x = 4 → reg st1.data .rdi = L.F + BitVec.ofNat 64 1280 ∧ reg st1.data .rsi = L.F + BitVec.ofNat 64 7648 ∧ reg st1.data .rdx = BitVec.ofNat 64 640) →
      Eventually C.tr P st1) : Eventually C.tr P st := by
  have hg := B.geo
  have hpl := rowPos_lt hr hz hx
  set p := rowPositions r z x with hp
  let rs : List Rk := [.pl 0 (1048 + 8 * x) 8, .fx (bk + BitVec.ofNat 64 (64 * p)) 64, .pl 0 (7648 + 128 * x) 128, .pl 0 7584 64]
  have hT : embT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, show 1048 + 8 * x + 8 ≤ 10752 by omega⟩
      · exact hB.rg.sub (by decide) (by omega)
      · exact ⟨by decide, by decide, show 7648 + 128 * x + 128 ≤ 10752 by omega⟩
      · exact ⟨by decide, by decide, by decide⟩
    · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Rk.Off, false_implies, implies_true, List.Pairwise.nil, and_true,
        true_and, show embT.f0 = 32 from rfl]
      omega
    · rcases i with _ | _ | _ | _ | i <;> simp [rs, embT] at h ⊢
  have hmask : Fw L masks st.data.dmem := hg.fw hm (ol := []) (by rw [List.append_nil]; exact h.chg) (by decide) (by decide) (fun _ h ↦ (nomatch h))
  have hpos : Ev (embT.env L rs st.data 0) (.load 1 0 8) p := (env_w (T := embT) (r := 1) (i := 0) (o := 1048 + 8 * x) (u := 0) (n := 8) rfl).trans (h.pos x hx)
  have h0 : (embT.env L rs st.data 0).base 0 = L.F := by rw [env_base (x := .pl 0 0 32) rfl]; exact BitVec.add_zero _
  refine embT.go hg B.cs B.code h.at_.live hT (by decide) h.at_.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (ret := 0) wEmb (fun lf hlf ↦ ?_) h.at_.pc fun lf hlf st1 hL ↦ ?_
  · simp only [embT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hq
    rcases hq with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [env_base (x := .pl 0 (1048 + 8 * x) 8) rfl]
      exact rcx.trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx (bk + BitVec.ofNat 64 (64 * p)) 64) rfl]
      refine (Ev.ptr (env := embT.env L rs st.data 0) (a := .reg .r13) (p := bk) h.pr.r13 ((hpos.shl (by decide : 3 < 64)).mul 8)).trans ?_
      rw [show p * 2 ^ 3 * 8 = 64 * p by omega]
      exact (BitVec.add_zero _).symm
    · rw [env_base (x := .pl 0 (7648 + 128 * x) 128) rfl]
      refine (Ev.ptr (p := L.F) (by show (embT.env L rs st.data 0).base 0 + 0#64 = _; rw [h0, BitVec.add_zero]) ((Ev.reg rax).mul 8)).trans ?_
      have := off_back L.F ((14 + 16 * x) * 8) 7536
      rw [show (14 + 16 * x) * 8 + 7536 = 7648 + 128 * x by omega] at this
      exact this
    · rw [env_base (x := .pl 0 7584 64) rfl]
      show (embT.env L rs st.data 0).base 0 + BitVec.ofInt 64 ((7584 + 8 * j : Nat) : Int) = L.F + BitVec.ofNat 64 7584 + BitVec.ofInt 64 ((8 * j : Nat) : Int)
      rw [h0, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.add_assoc]
  · obtain rfl := List.mem_singleton.1 hq
    refine ProverAsm.Witness.X64.Lanes.align_bound (r := 4) (k := 5) (by decide) ?_
    rw [env_base (x := .pl 0 7584 64) rfl]
    have := hg.al
    have e : (L.F + BitVec.ofNat 64 7584).toNat = L.F.toNat + 7584 := hg.addr (i := 0) (by decide) (by decide)
    show (L.F + BitVec.ofNat 64 7584).toNat % 32 = 0
    omega
  · simp only [embT, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨j, hj, hq⟩ := hq
    have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjj with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl <;> exact ⟨0, 7584, 64, rfl, by decide, hmask (_, _) (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial
  have hs := hpos.shl (m := 3) (by decide)
  have hu := hs.ult (.lit 12800) (by omega) (by decide)
  have hq := hs.eq (.lit 12800) (by omega) (by decide)
  have ha := eval_and (eval_not hu) (eval_not hq)
  have hx4 := eval_not (Ev.eq (env := embT.env L rs st.data 0) (n := 16 + (14 + 16 * x)) (m := 94) ((Ev.lit 16).add (Ev.reg (r := .rax) rax)) (.lit 94) (by omega) (by decide))
  -- What both leaves that go on leave.
  have key : ∀ S ∈ [wEmb.S1, wEmb.S2], lf.S = S → lf.stop = .at (if x = 4 then 262 else 151) →
      (x = 4 → reg st1.data .rdi = L.F + BitVec.ofNat 64 1280 ∧ reg st1.data .rsi = L.F + BitVec.ofNat 64 7648 ∧ reg st1.data .rdx = BitVec.ofNat 64 640) →
      Eventually C.tr P st1 := fun S hS eS hst hcall ↦ by
    subst eS
    obtain ⟨g1, g2, g3, g4, g5⟩ := emb_regs.1 _ hS
    have hc : Chg L S' (frl flPay) st.data.dmem st1.data.dmem := hL.chg g5 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨0, 7648 + 128 * x, 128, rfl, (0, 7648, 8288), by decide, rfl, by show 7648 ≤ _; omega, by show 7648 + 128 * x + 128 ≤ 8288; omega⟩
    have hc' : Chg L S' [(0, 7648 + 128 * x, 7648 + 128 * x + 128)] st.data.dmem st1.data.dmem := hL.chg g5 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨0, 7648 + 128 * x, 128, rfl, _, List.mem_singleton_self _, rfl, Nat.le_refl _, Nat.le_refl _⟩
    have hk : ∀ g ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data g = reg st.data g := fun g hg ↦ hL.reg (g4 g hg)
    have hkw : ∀ o, o + 8 ≤ 7648 + 128 * x → L.w st1.data.dmem 0 o = L.w st.data.dmem 0 o := fun o ho ↦ hg.w hc' (by decide) (show o + 8 ≤ 10752 by omega) fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨show 0 < 4 by decide, show 7648 + 128 * x + 128 ≤ 10752 by omega, fun _ ↦ .inr ho⟩
    refine cont st1 ⟨hL.at hst g1 h.at_.df h.at_.live hc flPay_ok, h.pr.keep fun g hg ↦ hk g (List.mem_cons_of_mem _ (List.mem_append_left [Reg64.r15] hg)), (hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r15, fun y hy ↦ (hkw _ (by omega)).trans (h.pos y hy), h.chg.join hc⟩ ?_ ?_ (fun y hy t ht ↦ ?_) hcall
    · exact (hL.reg g2).trans (((Ev.lit 16).add (Ev.reg rax)).trans (by rw [show 16 + (14 + 16 * x) = 14 + 16 * (x + 1) by omega]))
    · refine (hL.reg g3).trans ?_
      show ext .W64 (low .W64 (BitVec.ofNat 64 8) + low .W64 (reg st.data .rcx)) = _
      rw [low_W64, low_W64, ext_W64, rcx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    · rcases Nat.lt_or_ge y x with hyx | hyx
      · exact (hkw _ (by omega)).trans (he y hyx t ht)
      · obtain rfl : y = x := by omega
        rw [hL.w (r := 3) (i := 0) (o := 7648 + 128 * y) (n := 128) rfl (by omega)]
        have hv : loadSym lf.S.mem 3 (8 * t) 8 = packS 2 t := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with e | e <;> rw [e]
          · exact (emb_sym t ht).1
          · exact (emb_sym t ht).2
        rw [hv]
        refine packS_eval (fun i hi ↦ ?_) ht
        rw [env_load (x := .fx (bk + BitVec.ofNat 64 (64 * p)) 64) rfl]
        show wordAt _ (bk + BitVec.ofNat 64 (64 * p) + BitVec.ofNat 64 (8 * i)) = Bw (8 * p + i)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * p + 8 * i = 8 * (8 * p + i) by omega, hB.rg.wd h.at_.live (by omega)]
        exact hB.w _ (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have := cond1 hL.conds
    rw [ha] at this
    simp at this
    omega
  · have := cond1 hL.conds
    rw [hq] at this
    simp at this
    omega
  · have := cond1 hL.conds
    rw [hx4] at this
    simp at this
    exact key _ (by simp) rfl (by rw [ite_eq_right (by omega)]) fun e ↦ by omega
  · have := cond1 hL.conds
    rw [hx4] at this
    simp at this
    have hpt : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (embT.env L rs st.data 0) = L.F + BitVec.ofNat 64 o := fun o ↦ by
      show (embT.env L rs st.data 0).base 0 + BitVec.ofInt 64 (o : Int) = _
      rw [h0, BitVec.ofInt_natCast]
    exact key _ (by simp) rfl (by rw [ite_eq_left (by omega)]) fun _ ↦ ⟨(hL.reg emb_regs.2.1).trans (hpt 1280), (hL.reg emb_regs.2.2.1).trans (hpt 7648), hL.reg emb_regs.2.2.2⟩

/-- The ranges of the frame that a product writes. -/
def flPr : List (Nat × Nat) := [(32, 64), (96, 224), (448, 512), (672, 704)]

/-- **One position's products** (`268 → 268`, `136`). -/
theorem prod_step (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} {Pl : ℕ → Part} {r z x : Nat} (hr : r < 5) (hz : z < 64) (hx : x < 5)
    {st : MachineState} (h : SlI limPay L S' k d0 d1 bk rb r z 268 st) (rax : reg st.data .rax = BitVec.ofNat 64 (128 * x))
    (rsi : reg st.data .rsi = BitVec.ofNat 64 x) (he : ∀ y < 5, ∀ t < 16, L.w st.data.dmem 0 (1280 + 128 * y + 8 * t) = embW (psW Bw r z y) t)
    (hP : PayAt L Pl st.data.dmem) {P : MachineState → Prop}
    (cont : ∀ st1, SlI limPay L S' k d0 d1 bk rb r z (if x = 4 then 136 else 268) st1 → reg st1.data .rax = BitVec.ofNat 64 (128 * (x + 1)) →
      reg st1.data .rsi = BitVec.ofNat 64 (x + 1) → (∀ y < 5, ∀ t < 16, L.w st1.data.dmem 0 (1280 + 128 * y + 8 * t) = embW (psW Bw r z y) t) →
      PayAt L (payloadStep Bw r z Pl x) st1.data.dmem → Eventually C.tr P st1) : Eventually C.tr P st := by
  have hg := B.geo
  have hpl := rowPos_lt hr hz hx
  set p := rowPositions r z x with hp
  let rs : List Rk := [.pl 1 (192 * p) 192]
  have hT : (prodT x).Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, ⟨show 0 < 1920 by decide, show 1920 ≤ 10752 by decide⟩⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨by decide, by decide, show 192 * p + 192 ≤ 307200 by omega⟩
    · simp [rs, Rk.Off]
    · rcases i with _ | i <;> simp [rs] at h
  have hpos : Ev ((prodT x).env L rs st.data 0) (.load 0 (1048 + 8 * x) 8) p :=
    (env_w (T := prodT x) (r := 0) (i := 0) (o := 0) (u := 1048 + 8 * x) (n := 1920) rfl).trans ((congrArg (L.w st.data.dmem 0) (Nat.zero_add _)).trans (h.pos x hx))
  have h0 : ((prodT x).env L rs st.data 0).base 0 = L.F := by rw [env_base (x := .pl 0 0 1920) rfl]; exact BitVec.add_zero _
  obtain ⟨lv, hw, hlv⟩ := pr_leaves x hx
  refine (prodT x).go hg B.cs B.code h.at_.live hT (by show ∀ n ∈ [16, 17, 18, 19], n ∈ lcpiNs; decide) h.at_.rsp (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun _ h ↦ (nomatch h)) (ret := 0) hw (fun lf hlf ↦ ?_) h.at_.pc fun lf hlf st1 hL ↦ ?_
  · simp only [prodT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact rax
    · exact rsi
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .pl 1 (192 * p) 192) rfl]
    refine (Ev.ptr (env := (prodT x).env L rs st.data 0) (a := .reg .r12) (p := L.pl) h.pr.r12 ((hpos.add (hpos.mul 2)).shl (m := 6) (by decide))).trans ?_
    rw [show (p + p * 2) * 2 ^ 6 = 192 * p by omega]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.1 hq
    refine ProverAsm.Witness.X64.Lanes.align_bound (r := 1) (k := 4) (by decide) ?_
    rw [env_base (x := .pl 1 (192 * p) 192) rfl]
    have := hg.plAl
    have e : (L.pl + BitVec.ofNat 64 (192 * p)).toNat = L.pl.toNat + 192 * p := hg.addr (i := 1) (by decide) (show 192 * p < 307200 by omega)
    show (L.pl + BitVec.ofNat 64 (192 * p)).toNat % 16 = 0
    omega
  · rcases hlv lf hlf with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> trivial
  rcases hlv lf hlf with ⟨-, e⟩ | ⟨-, e⟩ | ⟨hst, -, hS⟩
  · have := hL.conds
    rw [e] at this
    have := cond1 this
    rw [eval_not (hpos.ult (.lit 1600) (by omega) (by decide))] at this
    simp at this
    omega
  · have := condAt hL.conds e
    rw [eval_not ((Ev.reg h.pr.r14).eq (.lit 1) (by decide) (by decide))] at this
    simp at this
  obtain ⟨g1, g2, g3, g4, g5⟩ := prod_regs x hx
  rw [← hS] at g1 g2 g3 g4 g5
  have hc' : Chg L S' (frl flPr ++ [(1, 192 * p, 192 * p + 192)]) st.data.dmem st1.data.dmem := hL.chg g5 fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 1920, rfl, (0, 32, 64), by simp [frl, flPr], rfl, by decide, by decide⟩
    · exact ⟨0, 0, 1920, rfl, (0, 96, 224), by simp [frl, flPr], rfl, by decide, by decide⟩
    · exact ⟨0, 0, 1920, rfl, (0, 448, 512), by simp [frl, flPr], rfl, by decide, by decide⟩
    · exact ⟨0, 0, 1920, rfl, (0, 672, 704), by simp [frl, flPr], rfl, by decide, by decide⟩
    · exact ⟨1, 192 * p, 192, rfl, (1, 192 * p, 192 * p + 192), by simp, rfl, Nat.le_refl _, Nat.le_refl _⟩
  have hcl : ∀ q ∈ frl flPr ++ [(1, 192 * p, 192 * p + 192)], q.1 < 4 ∧ q.2.2 ≤ sz q.1 ∧ (q.1 = 0 → q.2.2 ≤ 704) ∧ (q.1 = 1 → q = (1, 192 * p, 192 * p + 192)) := fun q hq ↦ by
    simp only [frl, flPr, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl) | rfl
    · exact ⟨by decide, by decide, by decide, by simp⟩
    · exact ⟨by decide, by decide, by decide, by simp⟩
    · exact ⟨by decide, by decide, by decide, by simp⟩
    · exact ⟨by decide, by decide, by decide, by simp⟩
    · exact ⟨show 1 < 4 by decide, show 192 * p + 192 ≤ 307200 by omega, by simp, fun _ ↦ rfl⟩
  have hc : Chg L S' limPay st.data.dmem st1.data.dmem := hc'.mono fun q hq ↦ by
    simp only [frl, flPr, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl) | rfl
    · exact ⟨(0, 32, 64), by decide, rfl, by decide, by decide⟩
    · exact ⟨(0, 96, 224), by decide, rfl, by decide, by decide⟩
    · exact ⟨(0, 448, 512), by decide, rfl, by decide, by decide⟩
    · exact ⟨(0, 672, 704), by decide, rfl, by decide, by decide⟩
    · exact ⟨(1, 0, plBytes), by decide, rfl, Nat.zero_le _, show 192 * p + 192 ≤ 307200 by omega⟩
  have hk : ∀ g ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data g = reg st.data g := fun g hg ↦ hL.reg (g4 g hg)
  have hkw : ∀ o, 704 ≤ o → o + 8 ≤ 10752 → L.w st1.data.dmem 0 o = L.w st.data.dmem 0 o := fun o h1 h2 ↦ hg.w hc' (by decide) h2 fun q hq ↦
    ⟨(hcl q hq).1, (hcl q hq).2.1, fun e ↦ .inl (Nat.le_trans ((hcl q hq).2.2.1 e) h1)⟩
  have hload : ∀ j, ∀ t < 16, (Sym.load 0 (eO x j + 8 * t) 8).eval ((prodT x).env L rs st.data 0) = embW (psW Bw r z ((x + j) % 5)) t := fun j t ht ↦ by
    rw [env_w (T := prodT x) (r := 0) (i := 0) (o := 0) (n := 1920) rfl, Nat.zero_add]
    exact he _ (Nat.mod_lt _ (by decide)) t ht
  refine cont st1 ⟨hL.at hst g1 h.at_.df h.at_.live hc limPay_ok, h.pr.keep fun g hg ↦ hk g (List.mem_cons_of_mem _ (List.mem_append_left [Reg64.r15] hg)), (hk _ (by simp)).trans h.rbx, (hk _ (by simp)).trans h.r15, fun y hy ↦ (hkw _ (by omega) (by omega)).trans (h.pos y hy), h.chg.join hc⟩ (hL.reg g2) (hL.reg g3)
    (fun y hy t ht ↦ (hkw _ (by omega) (by omega)).trans (he y hy t ht)) fun q hq i hi ↦ ?_
  unfold payloadStep
  dsimp only
  by_cases hqp : q = p
  · subst hqp
    rw [← hp, Function.update_self, part_word, hL.w (r := 1) (i := 1) (o := 192 * p) (n := 192) rfl (by omega), hS, isPack_eval (prod_sym x hx i hi)]
    have hpk : (packOf i).1.1 < 32 ∧ (packOf i).2.1 < 32 := by
      unfold packOf
      dsimp only
      split
      · constructor <;> dsimp only <;> omega
      · split <;> constructor <;> dsimp only <;> omega
    rw [prodS_eval (hload 0) (hload 1) (hload 2) hpk.1, prodS_eval (hload 0) (hload 1) (hload 2) hpk.2]
    rw [show (x + 0) % 5 = x by omega]
    rfl
  · rw [← hp, Function.update_of_ne hqp, ← hP q hq i hi]
    refine hg.w hc' (by decide) (show 192 * q + 8 * i + 8 ≤ 307200 by omega) fun u hu ↦ ⟨(hcl u hu).1, (hcl u hu).2.1, fun e ↦ ?_⟩
    rw [(hcl u hu).2.2.2 e]
    dsimp only
    omega

/-! ## The loops -/

/-- The five positions' words embedded (`151 → 262`). -/
theorem emb_loop (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {r z : Nat} (hr : r < 5) (hz : z < 64) (hm : Fw L masks d1)
    {P : MachineState → Prop} (cont : ∀ st1, SlI (frl flPay) L S' k d0 d1 bk rb r z 262 st1 →
      (∀ y < 5, ∀ t < 16, L.w st1.data.dmem 0 (7648 + 128 * y + 8 * t) = embW (psW Bw r z y) t) →
      reg st1.data .rdi = L.F + BitVec.ofNat 64 1280 → reg st1.data .rsi = L.F + BitVec.ofNat 64 7648 → reg st1.data .rdx = BitVec.ofNat 64 640 →
      Eventually C.tr P st1) : ∀ n x, x + n = 4 → ∀ st, SlI (frl flPay) L S' k d0 d1 bk rb r z 151 st → reg st.data .rax = BitVec.ofNat 64 (14 + 16 * x) →
      reg st.data .rcx = L.F + BitVec.ofNat 64 (1048 + 8 * x) →
      (∀ y < x, ∀ t < 16, L.w st.data.dmem 0 (7648 + 128 * y + 8 * t) = embW (psW Bw r z y) t) → Eventually C.tr P st
  | 0, x, hx, st, h, h1, h2, he => by
    obtain rfl : x = 4 := by omega
    exact emb_step B hB hr hz (by decide) h h1 h2 hm he fun st1 g _ _ g3 g4 ↦ cont st1 g g3 (g4 rfl).1 (g4 rfl).2.1 (g4 rfl).2.2
  | n + 1, x, hx, st, h, h1, h2, he => emb_step B hB hr hz (by omega) h h1 h2 hm he fun st1 g g1 g2 g3 _ ↦
      emb_loop B hB hr hz hm cont n (x + 1) (by omega) st1 (by rwa [ite_eq_right (by omega)] at g) g1 g2 g3

/-- The five positions' products (`268 → 136`). -/
theorem prod_loop (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} {Pl : ℕ → Part} {r z : Nat} (hr : r < 5) (hz : z < 64)
    {P : MachineState → Prop} (cont : ∀ st1, SlI limPay L S' k d0 d1 bk rb r z 136 st1 → PayAt L ((List.range 5).foldl (payloadStep Bw r z) Pl) st1.data.dmem →
      Eventually C.tr P st1) : ∀ n x, x + n = 4 → ∀ st, SlI limPay L S' k d0 d1 bk rb r z 268 st → reg st.data .rax = BitVec.ofNat 64 (128 * x) →
      reg st.data .rsi = BitVec.ofNat 64 x → (∀ y < 5, ∀ t < 16, L.w st.data.dmem 0 (1280 + 128 * y + 8 * t) = embW (psW Bw r z y) t) →
      PayAt L ((List.range x).foldl (payloadStep Bw r z) Pl) st.data.dmem → Eventually C.tr P st
  | 0, x, hx, st, h, h1, h2, he, hP => by
    obtain rfl : x = 4 := by omega
    exact prod_step B hr hz (by decide) h h1 h2 he hP fun st1 g _ _ _ g3 ↦ cont st1 g (by rwa [List.range_succ, List.foldl_append])
  | n + 1, x, hx, st, h, h1, h2, he, hP => prod_step B hr hz (by omega) h h1 h2 he hP fun st1 g g1 g2 g3 g4 ↦
      prod_loop B hr hz cont n (x + 1) (by omega) st1 (by rwa [ite_eq_right (by omega)] at g) g1 g2 g3 (by rwa [List.range_succ, List.foldl_append])

/-- A walk that writes nothing, at a loop's head or end. -/
theorem smT_ok : smT.Ok L S' C d0 [] :=
  ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩

theorem Body.sm (B : Body L S' C k d0) {i n : Nat} {cuts : List Nat} {lv : List Leaf} (hw : runZ ProverPartClosure1.code jumps cuts n i smT.tpl.S = some lv)
    (hret : ∀ lf ∈ lv, ∃ j, lf.stop = .at j) {st : MachineState} (h : At L S' k d0 i st) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, Lf k smT L [] 0 st.data lf st1 → Eventually C.tr P st1) : Eventually C.tr P st :=
  smT.go B.geo B.cs B.code h.live smT_ok (by decide) h.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h))
    (ret := 0) hw (fun lf hlf ↦ by obtain ⟨j, e⟩ := hret lf hlf; rw [e]; trivial) h.pc cont

/-- A walk with no write leaves memory as it was. -/
theorem Lf.same {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {st : MachineState} (h : Lf k T L rs ret m lf st) (hm : lf.S.mem = []) :
    Chg L S' [] m.dmem st.data.dmem := h.chg (lim := []) (by simp [writesWithin, hm]) fun _ h ↦ (nomatch h)

omit [Host] in
theorem Chg.nil {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (h : Chg L S' [] d d') : Chg L S' lim d d' := h.mono fun _ h ↦ (nomatch h)

theorem PayAt.keep (hg : Geo L S' C) {Pl : ℕ → Part} {d d' : DataMem} (h : PayAt L Pl d) {lim : List (Nat × Nat × Nat)} (hc : Chg L S' lim d d')
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ p.1 ≠ 1) : PayAt L Pl d' := fun p hp i hi ↦
  (hg.w hc (by decide) (show 192 * p + 8 * i + 8 ≤ 307200 by omega) fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.1, fun e ↦ absurd e (hl q hq).2.2⟩).trans (h p hp i hi)

/-- **A slice** (`139 → 136`). -/
theorem slice_step (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {Pl : ℕ → Part} {r z : Nat} (hr : r < 5) (hz : z < 64)
    {st : MachineState} (h : At L S' k d0 139 st) (pr : PayR L bk rb st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (320 * r))
    (r15 : reg st.data .r15 = BitVec.ofNat 64 z) (hm : Fw L masks st.data.dmem) (hP : PayAt L Pl st.data.dmem) {P : MachineState → Prop}
    (cont : ∀ st1, SlI limPay L S' k d0 st.data.dmem bk rb r z 136 st1 → PayAt L ((List.range 5).foldl (payloadStep Bw r z) Pl) st1.data.dmem → Eventually C.tr P st1) :
    Eventually C.tr P st := by
  have hg := B.geo
  refine pos_step B h pr rbx r15 fun st1 h1 a1 c1 ↦ ?_
  refine emb_loop B hB hr hz hm (fun st2 h2 e2 di si dx ↦ ?_) 4 0 rfl st1 h1 a1 c1 fun _ h ↦ absurd h (Nat.not_lt_zero _)
  refine B.memcpy h2.at_ di si dx (by decide) (by decide) (by decide) fun st3 h3 k3 c3 w3 ↦ ?_
  have hc3 : Chg L S' (frl flPay) st.data.dmem st3.data.dmem := h2.chg.join (c3.mono fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨(0, 1280, 1920), by decide, rfl, by decide, by decide⟩)
  have hw3 : ∀ o, o + 8 ≤ 1280 → L.w st3.data.dmem 0 o = L.w st2.data.dmem 0 o := fun o ho ↦ hg.w c3 (by decide) (show o + 8 ≤ 10752 by omega) fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨by decide, by decide, fun _ ↦ .inr ho⟩
  refine B.sm wTst (fun lf hlf ↦ ?_) h3 fun lf hlf st4 hL ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨_, rfl⟩
  have h14 : reg st3.data .r14 = BitVec.ofNat 64 1 := (k3 _ rfl).trans h2.pr.r14
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have := cond1 hL.conds
    have e : (Sym.bin .and .W64 (.reg .r14) (.reg .r14)).eval (smT.env L [] st3.data 0) = BitVec.ofNat 64 1 := by
      show ext .W64 (low .W64 (reg st3.data .r14) &&& low .W64 (reg st3.data .r14)) = _
      rw [h14]
      rfl
    rw [Ev.eq (n := 1) (m := 0) e (.lit 0) (by decide) (by decide)] at this
    simp at this
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := sm_regs
  have c4 : Chg L S' [] st3.data.dmem st4.data.dmem := hL.same g5
  have hw4 : ∀ i < 4, ∀ o, o + 8 ≤ sz i → L.w st4.data.dmem i o = L.w st3.data.dmem i o := fun i hi o ho ↦ hg.w c4 hi ho fun _ h ↦ (nomatch h)
  have k4 : ∀ g, g ≠ .rsp → g ≠ .rax → g ≠ .rsi → reg st4.data g = reg st3.data g := fun g a b c ↦ hL.reg (g1 g (mem_allRegs g) a b c)
  have hP4 : PayAt L Pl st4.data.dmem := hP.keep hg (hc3.join c4.nil) fun p hp ↦ by
    simp only [frl, flPay, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  refine prod_loop B (Bw := Bw) (Pl := Pl) hr hz cont 4 0 rfl st4 ⟨hL.at rfl g2 h3.df h3.live c4 fun _ h ↦ (nomatch h), ?_, ?_, ?_, fun y hy ↦ ?_, ?_⟩ (hL.reg g3) (hL.reg g4)
    (fun y hy t ht ↦ ?_) hP4
  · exact h2.pr.keep fun g hg ↦ (k4 g (by rintro rfl; simp at hg) (by rintro rfl; simp at hg) (by rintro rfl; simp at hg)).trans (k3 g (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> rfl))
  · exact ((k4 _ (by decide) (by decide) (by decide)).trans (k3 _ rfl)).trans h2.rbx
  · exact ((k4 _ (by decide) (by decide) (by decide)).trans (k3 _ rfl)).trans h2.r15
  · exact ((hw4 0 (by decide) _ (show 1048 + 8 * y + 8 ≤ 10752 by omega)).trans (hw3 _ (by omega))).trans (h2.pos y hy)
  · exact (hc3.join c4.nil).mono fun p hp ↦ ⟨p, List.mem_append_left _ hp, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · rw [hw4 0 (by decide) _ (show 1280 + 128 * y + 8 * t + 8 ≤ 10752 by omega), Nat.add_assoc, w3 _ (by omega), ← Nat.add_assoc]
    exact e2 y hy t ht

/-- The slices of a row (`139 → 489`). -/
theorem slices (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {Pl : ℕ → Part} {r : Nat} (hr : r < 5) (hm : Fw L masks d1)
    {P : MachineState → Prop} (cont : ∀ st1, At L S' k d0 489 st1 → PayR L bk rb st1.data → Chg L S' limPay d1 st1.data.dmem →
      PayAt L (rowF Bw r Pl) st1.data.dmem → Eventually C.tr P st1) :
    ∀ z, z < 64 → ∀ st, At L S' k d0 139 st → PayR L bk rb st.data → reg st.data .rbx = BitVec.ofNat 64 (320 * r) → reg st.data .r15 = BitVec.ofNat 64 z →
      Chg L S' limPay d1 st.data.dmem → PayAt L ((List.range z).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep Bw r z) pl) Pl) st.data.dmem → Eventually C.tr P st := by
  intro z hz st h pr rbx r15 hc hP
  have hg := B.geo
  refine slice_step B hB hr hz h pr rbx r15 (hg.fw hm hc (by decide) (by decide) (by decide)) hP fun st1 h1 hP1 ↦ ?_
  refine B.sm wNxt (fun lf hlf ↦ ?_) h1.at_ fun lf hlf st2 hL ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, g1, g2, g3, -⟩ := sm_regs
  have hP2 : PayAt L ((List.range (z + 1)).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep Bw r z) pl) Pl) st1.data.dmem := by
    rw [List.range_succ (n := z), List.foldl_append]; exact hP1
  have hq := Ev.eq (env := smT.env L [] st1.data 0) (n := z + 1) (m := 64) (Ev.reg (r := .r15) h1.r15) (.lit 64) (by omega) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h64 := cond1 hL.conds
    rw [hq] at h64
    obtain rfl : z = 63 := by simpa using h64
    have c2 : Chg L S' [] st1.data.dmem st2.data.dmem := hL.same g3
    have k2 : ∀ g, g ≠ .rsp → reg st2.data g = reg st1.data g := fun g a ↦ hL.reg (g1 g (mem_allRegs g) a)
    exact cont st2 (hL.at rfl g2 h1.at_.df h1.at_.live c2 fun _ h ↦ (nomatch h)) (h1.pr.keep fun g hg ↦ k2 g (by rintro rfl; simp at hg)) ((hc.join h1.chg).join c2.nil)
      (hP2.keep hg c2 fun _ h ↦ (nomatch h))
  · have h64 := cond1 hL.conds
    rw [hq] at h64
    have hne : z + 1 ≠ 64 := by simpa using h64
    have c2 : Chg L S' [] st1.data.dmem st2.data.dmem := hL.same g3
    have k2 : ∀ g, g ≠ .rsp → reg st2.data g = reg st1.data g := fun g a ↦ hL.reg (g1 g (mem_allRegs g) a)
    exact slices B hB hr hm cont (z + 1) (by omega) st2 (hL.at rfl g2 h1.at_.df h1.at_.live c2 fun _ h ↦ (nomatch h)) (h1.pr.keep fun g hg ↦ k2 g (by rintro rfl; simp at hg))
      ((k2 _ (by decide)).trans h1.rbx) ((k2 _ (by decide)).trans h1.r15) ((hc.join h1.chg).join c2.nil) (hP2.keep hg c2 fun _ h ↦ (nomatch h))
termination_by z => 64 - z

/-- What the payloads' loop writes. -/
@[expose] def limPl : List (Nat × Nat × Nat) := frl ((64, 72) :: flPay) ++ [(1, 0, plBytes)]

omit [Host] in
theorem limPl_ok : LimOk limPl := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  · exact limPay_ok p hp

omit [Host] in
theorem limPl_of {d d' : DataMem} (h : Chg L S' limPay d d') : Chg L S' limPl d d' :=
  h.mono fun p hp ↦ ⟨p, List.mem_cons_of_mem _ hp, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- A row's head (`128 → 139`). -/
theorem row_head (B : Body L S' C k d0) {r : Nat} {st : MachineState} (h : At L S' k d0 128 st) (rax : reg st.data .rax = BitVec.ofNat 64 r) {P : MachineState → Prop}
    (cont : ∀ st1, At L S' k d0 139 st1 → (∀ g ∈ [Reg64.rbp, .r12, .r13, .r14], reg st1.data g = reg st.data g) → reg st1.data .rbx = BitVec.ofNat 64 (320 * r) →
      reg st1.data .r15 = BitVec.ofNat 64 0 → L.w st1.data.dmem 0 64 = BitVec.ofNat 64 (r + 1) → Chg L S' [(0, 64, 72)] st.data.dmem st1.data.dmem → Eventually C.tr P st1) :
    Eventually C.tr P st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, r1, r2, r3, r4, r5, r6⟩ := sm_regs
  refine B.sm wRow (fun lf hlf ↦ ?_) h fun lf hlf st1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    exact ⟨_, rfl⟩
  obtain rfl := List.mem_singleton.1 hlf
  have c1 : Chg L S' [(0, 64, 72)] st.data.dmem st1.data.dmem := hL.chg r6 fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨0, 0, 80, rfl, _, List.mem_singleton_self _, rfl, by decide, by decide⟩
  have erx : Ev (smT.env L [] st.data 0) (.bin .shl .W64 (.reg .rax) (.lit 6)) (r * 2 ^ 6) := (Ev.reg (r := .rax) rax).shl (by decide)
  have e : r * 2 ^ 6 + r * 2 ^ 6 * 4 = 320 * r := by omega
  refine cont st1 (hL.at rfl r2 h.df h.live c1 fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩) (fun g hg ↦ hL.reg (r1 g hg))
    ((hL.reg r4).trans ((erx.add (erx.mul 4)).trans (by rw [e]))) (hL.reg r3) ?_ c1
  refine (hL.w (r := 0) (i := 0) (o := 0) (n := 80) (u := 64) rfl (by decide)).trans ?_
  rw [r5]
  exact Ev.add (Ev.reg (r := .rax) rax) (.lit 1)

/-- **A row** (`128 → 489`). -/
theorem row_step (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {Q : ℕ → Part} (hm : Fw L masks d1) {r : Nat} (hr : r < 5)
    {st : MachineState} (h : At L S' k d0 128 st) (pr : PayR L bk rb st.data) (rax : reg st.data .rax = BitVec.ofNat 64 r) (hc : Chg L S' limPl d1 st.data.dmem)
    (hP : PayAt L Q st.data.dmem) {P : MachineState → Prop}
    (cont : ∀ st1, At L S' k d0 489 st1 → PayR L bk rb st1.data → L.w st1.data.dmem 0 64 = BitVec.ofNat 64 (r + 1) → Chg L S' limPl d1 st1.data.dmem →
      PayAt L (rowF Bw r Q) st1.data.dmem → Eventually C.tr P st1) : Eventually C.tr P st := by
  have hg := B.geo
  refine row_head B h rax fun st1 h1 k1 b1 f1 w1 c1 ↦ ?_
  have hc1 : Chg L S' limPl d1 st1.data.dmem :=
    hc.join (c1.mono fun p hp ↦ ⟨(0, 64, 72), List.mem_cons_self, by rw [List.mem_singleton.1 hp], by rw [List.mem_singleton.1 hp], by rw [List.mem_singleton.1 hp]⟩)
  have hm1 : Fw L masks st1.data.dmem := hg.fw hm hc1 (by decide) (by decide) (by decide)
  have hP1 : PayAt L Q st1.data.dmem := hP.keep hg c1 fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide, by decide⟩
  have hw : Fw L [(64, BitVec.ofNat 64 (r + 1))] st1.data.dmem := Fw.cons (l := []) (fun _ h ↦ (nomatch h)) w1
  have go : ∀ st2, At L S' k d0 489 st2 → PayR L bk rb st2.data → Chg L S' limPay st1.data.dmem st2.data.dmem → PayAt L (rowF Bw r Q) st2.data.dmem →
      Eventually C.tr P st2 := fun st2 h2 pr2 c2 hP2 ↦ by
    have hw2 : Fw L [(64, BitVec.ofNat 64 (r + 1))] st2.data.dmem := hg.fw hw c2 (by show avoids flPay [64] = true; decide) (by decide) (by decide)
    exact cont st2 h2 pr2 (hw2 (64, BitVec.ofNat 64 (r + 1)) (List.mem_singleton_self _)) (hc1.join (limPl_of c2)) hP2
  have key := slices B hB (Pl := Q) hr hm1 go 0 (by decide) st1 h1 (pr.keep k1) b1 f1 (fun _ _ _ ↦ rfl) hP1
  exact key

/-- The rows from `r` on (`128 → 493`). -/
theorem rows_loop (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {Pl : ℕ → Part} (hm : Fw L masks d1)
    {P : MachineState → Prop} (cont : ∀ st1, At L S' k d0 493 st1 → PayR L bk rb st1.data → Chg L S' limPl d1 st1.data.dmem →
      PayAt L (payloadsLoop Bw Pl) st1.data.dmem → Eventually C.tr P st1) :
    ∀ r, r < 5 → ∀ st, At L S' k d0 128 st → PayR L bk rb st.data → reg st.data .rax = BitVec.ofNat 64 r → Chg L S' limPl d1 st.data.dmem →
      PayAt L ((List.range r).foldl (fun pl r ↦ rowF Bw r pl) Pl) st.data.dmem → Eventually C.tr P st := by
  intro r hr st h pr rax hc hP
  have hg := B.geo
  obtain ⟨-, -, -, -, -, -, -, -, e1, e2, e3, e4, -⟩ := sm_regs
  refine row_step B hB hm hr h pr rax hc hP fun st2 h2 pr2 w2 c2 hP2 ↦ ?_
  refine B.sm wEnd (fun lf hlf ↦ ?_) h2 fun lf hlf st3 hL ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨_, rfl⟩
  have hv : Ev (smT.env L [] st2.data 0) (.load 0 64 8) (r + 1) := (env_w (T := smT) (r := 0) (i := 0) (o := 0) (n := 80) rfl).trans w2
  have hq := eval_not (hv.eq (.lit 5) (by omega) (by decide))
  have hP3 : PayAt L ((List.range (r + 1)).foldl (fun pl r ↦ rowF Bw r pl) Pl) st2.data.dmem := by
    rw [List.range_succ (n := r), List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hP2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    have hne : r + 1 ≠ 5 := by simpa using h5
    have c3 : Chg L S' [] st2.data.dmem st3.data.dmem := hL.same e4
    have k3 : ∀ g, g ≠ .rsp → g ≠ .rax → reg st3.data g = reg st2.data g := fun g a b ↦ hL.reg (e1 g (mem_allRegs g) a b)
    exact rows_loop B hB hm cont (r + 1) (by omega) st3 (hL.at rfl e2 h2.df h2.live c3 fun _ h ↦ (nomatch h))
      (pr2.keep fun g hg ↦ k3 g (by rintro rfl; simp at hg) (by rintro rfl; simp at hg)) ((hL.reg e3).trans hv) (c2.join c3.nil)
      (hP3.keep hg c3 fun _ h ↦ (nomatch h))
  · have h5 := cond1 hL.conds
    rw [hq] at h5
    obtain rfl : r = 4 := by simpa using h5
    have c3 : Chg L S' [] st2.data.dmem st3.data.dmem := hL.same e4
    have k3 : ∀ g, g ≠ .rsp → g ≠ .rax → reg st3.data g = reg st2.data g := fun g a b ↦ hL.reg (e1 g (mem_allRegs g) a b)
    exact cont st3 (hL.at rfl e2 h2.df h2.live c3 fun _ h ↦ (nomatch h))
      (pr2.keep fun g hg ↦ k3 g (by rintro rfl; simp at hg) (by rintro rfl; simp at hg)) (c2.join c3.nil)
      (hP3.keep hg c3 fun _ h ↦ (nomatch h))
termination_by r => 5 - r

/-- **The payloads' loop** (`128 → 493`): the payloads' block holds `payloadsLoop`'s payloads. -/
theorem pay_stage (B : Body L S' C k d0) {Bw : ℕ → BitVec 64} (hB : BlkAt L S' C d0 bk Bw) {Pl : ℕ → Part} {st : MachineState} (h : At L S' k d0 128 st)
    (pr : PayR L bk rb st.data) (rax : reg st.data .rax = BitVec.ofNat 64 0) (hm : Fw L masks st.data.dmem) (hP : PayAt L Pl st.data.dmem) {P : MachineState → Prop}
    (cont : ∀ st1, At L S' k d0 493 st1 → PayR L bk rb st1.data → Chg L S' limPl st.data.dmem st1.data.dmem →
      PayAt L (payloadsLoop Bw Pl) st1.data.dmem → Eventually C.tr P st1) : Eventually C.tr P st :=
  rows_loop B hB hm cont 0 (by decide) st h pr rax (fun _ _ _ ↦ rfl) hP

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
