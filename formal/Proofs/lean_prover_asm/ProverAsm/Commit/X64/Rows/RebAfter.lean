module

public import ProverAsm.Commit.X64.Rows.FreeSite
import ProverAsm.Bus.X64.LayoutOf.Body.Entry
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: from `Rebuild::run`'s end to the places (729 to 756)

`rebuild_after`: the vector of the rows built is on the frame; the blocks of the sub-blocks' rows and of the records are
freed. At 756 the walk starts again, with the runtime's state there: the rows built and the sub-blocks are two of its blocks.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.RowsDisp (runSite RunEnd)

set_option Elab.async false

@[expose] public section

/-- The ghosts after the dispatch: ghost 57 is the address of `free`'s GOT slot, ghost 34 that of `IN_TASK`'s
byte. -/
def gF [Kraken.Labels] (it : BitVec 64) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 57 then gotAddr "free" else if j = 34 then it else g j

/-- The frame's offsets that `Rebuild::run`'s dispatch keeps. -/
def offRun (i : Nat) : Bool :=
  (runSite.wr ++ runSite.pre).all fun w => decide (i < w.1) || decide (w.1 + w.2 ≤ i)

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep maxG nl n : Nat} {σ0 σ σv : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat}
  {ev tb : BitVec 64} {m0 : MachineData} {cap : Nat} {L : List (BitVec 64 × Nat)} {cs : List Coset}
  {g : Nat → BitVec 64} {st1 st : MachineState} {d : DataMem}

/-- **The seven regions, at a later point**, are mapped and the walk's. -/
theorem held7 (hC : Ctx 608 S [] σv { m0 with dmem := d }) {len : Nat}
    (hG : ∀ r ∈ gl ps len m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S { m0 with dmem := d } (off r.1 i))
    {c : Cut2} (hr : ∀ i < 7, (c.regions g)[i]? = [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24),
      (reg m0 .rsi, 48), (reg m0 .rdx, 72), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]?) :
    ∀ r < 7, ∀ b z, (c.regions g)[r]? = some (b, z) → ∀ i < z, (d.get? (off b i)).isSome ∧
      ¬Out 608 [] σv S { m0 with dmem := d } (off b i) := fun r h7 b z hb i hi => by
  rw [hr r h7] at hb
  have key : ∀ x ∈ gl ps len m0, ∀ i < x.2, (d.get? (off x.1 i)).isSome ∧
      ¬Out 608 [] σv S { m0 with dmem := d } (off x.1 i) := fun x hx i hi =>
    ⟨((hG x hx).2 i hi).1, ((hG x hx).2 i hi).not_out hC⟩
  have mO : ∀ {x}, x ∈ objs ps len (reg m0 .rcx) m0 → x ∈ gl ps len m0 := fun h => List.mem_append_left _ h
  have mG : ∀ {x}, x ∈ [(off (rspOf m0) 8, 8), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)] →
    x ∈ gl ps len m0 := fun h => List.mem_append_right _ h
  match r, h7, hb with
  | 0, _, hb =>
    cases hb
    have h := frame_ok hC (frame_in hC (j := i) hi).1 (frame_in hC (j := i) hi).2
    exact ⟨h.1, h.2.2⟩
  | 1, _, hb => cases hb; exact key _ (mO List.mem_cons_self) i hi
  | 2, _, hb => cases hb; exact key _ (mO (List.mem_cons_of_mem _ List.mem_cons_self)) i hi
  | 3, _, hb => cases hb; exact key _ (mO (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) i hi
  | 4, _, hb => cases hb; exact key _ (mG (List.mem_cons_of_mem _ List.mem_cons_self)) i hi
  | 5, _, hb => cases hb; exact key _ (mG (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) i hi
  | 6, _, hb => cases hb; exact key _ (mG List.mem_cons_self) i hi

/-- **The GOT slot of `free`**, as region 7 of a cut of the frees. -/
theorem slot7 (hC : Ctx 608 S [] σv { m0 with dmem := d }) {len : Nat}
    (hG : ∀ r ∈ gl ps len m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S { m0 with dmem := d } (off r.1 i))
    (hres : GotApart (reg m0 .rdi) 24) {B : Cut2} (hrs : B.rs = rs1 ++ [(57, 8)]) (hro : B.ro = [2, 3, 4, 5, 6, 7])
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608) (h5 : g 5 = reg m0 .rdi) (h57 : g 57 = gotAddr "free") :
    ∀ r, 7 ≤ r → ∀ b z, (B.regions g)[r]? = some (b, z) → r ∈ B.ro ∧ NoWrap b z ∧
      (∀ i < z, (d.get? (off b i)).isSome ∧ ¬Out 608 [] σv S { m0 with dmem := d } (off b i)) ∧
      ∀ r' b' z', r' ∉ B.ro → (B.regions g)[r']? = some (b', z') → Apart b' z' b z := fun r h7 b z hb => by
  have hr : B.regions g = (rs1 ++ [(57, 8)]).map fun p : Nat × Nat => (g p.1, p.2) := by
    show B.rs.map _ = _
    rw [hrs]
  have hlt : r < 8 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hr] at this
    exact this
  obtain rfl : r = 7 := by omega
  rw [hr] at hb
  have hb : some (g 57, 8) = some (b, z) := hb
  cases hb
  rw [h57, hro]
  have hm := hG (gotAddr "free", 8) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  refine ⟨by decide, hm.1, fun i hi => ⟨(hm.2 i hi).1, (hm.2 i hi).not_out hC⟩, fun r' b' z' hro' hb' => ?_⟩
  have hlt' : r' < 8 := by
    have := (List.getElem?_eq_some_iff.mp hb').1
    rw [hr] at this
    exact this
  rw [hr] at hb'
  match r', hlt', hb' with
  | 0, _, hb' =>
    have hb' : some (g 17, 616) = some (b', z') := hb'
    cases hb'
    rw [h17]
    refine apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) (fun i hi => ?_) fun i hi => (hm.2 i hi).2.2.1
    have := frame_in hC (j := i) hi
    exact frame_stack hC this.1 this.2
  | 1, _, hb' =>
    have hb' : some (g 5, 24) = some (b', z') := hb'
    cases hb'
    rw [h5]
    exact apart_of_pt (by decide) (by decide) fun i hi j hj he => blk_not_got hres (by norm_num) hi
      (by simp [runtimeSyms]) hj he
  | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => simp at hro'

/-- The byte of a GOT slot is the same at two points. -/
theorem got_same {σ σ' : RtState} {d d' : DataMem} (h : GotSlots σ d) (h' : GotSlots σ' d') {l : Kraken.Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i) :=
  (GotSlots.byte h' hl hi).trans (GotSlots.byte h hl hi).symm

/-- The first seven regions at a cut of the frees. -/
theorem free7 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g1 : Nat → BitVec 64}
    {l : List (BitVec 64 × Nat)} (hrs : c.rs = rs1 ++ [(57, 8)]) (hG : GotG { m0 with dmem := d } g1)
    (hF : FreeG rt σv { m0 with dmem := d } g1 l g st.data)
    (hA : At2 k { m0 with dmem := d } 608 (Out 608 [] σv S { m0 with dmem := d }) (Hp σv { m0 with dmem := d }) c P g st
      (rtRel σv.own)) :
    ∀ i < 7, (c.regions g)[i]? = [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24),
      (reg m0 .rsi, 48), (reg m0 .rdx, 72), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]? := by
  have hg := hF.got hG
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 (m0 := { m0 with dmem := d }) hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h18 := hg.g18
  have h19 := hg.g19
  have h20 : g 20 = off (rspOf m0) 8 := hg.g20
  have hr : c.regions g = (rs1 ++ [(57, 8)]).map fun p : Nat × Nat => (g p.1, p.2) := by
    show c.rs.map _ = _
    rw [hrs]
  intro i hi
  rw [hr, ← h17, ← h5, ← h4, ← h3, ← h18, ← h19, ← h20]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- **The site at the end of the frees**: the blocks `L'` are left, with their bytes. -/
theorem frees_site {L : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat} {bs bl L' : List (BitVec 64 × Nat)}
    {W : BitVec 64 → Prop} (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) (hsub : ∀ b ∈ bl, b ∈ L) (hn : bl.Nodup) {c : Cut2}
    {g1 : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} (hrs : c.rs = rs1 ++ [(57, 8)])
    (hG : GotG { m0 with dmem := d } g1)
    (hA : At2 k { m0 with dmem := d } 608 (Out 608 [] (own2 σ bl) S { m0 with dmem := d })
      (Hp (own2 σ bl) { m0 with dmem := d }) c (FreeG rt (own2 σ bl) { m0 with dmem := d } g1 l) g st
      (rtRel (own2 σ bl).own)) (hc : DirtyOk 608 c = true) (hx : ExOk 608 [1] c [] = true)
    (hl : ∀ b, b ∈ l ↔ b ∉ bl ∧ b ∈ σ.live) (hL : ∀ b ∈ L', b ∈ L ∧ b ∉ bl) (hbs : ∀ b ∈ bs, b ∉ bl → b ∈ L') :
    ∃ σ3, σ3.live = l ∧ AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L' σ3 ls L'
        (fun q => W q ∨ InRange (reg m0 .rdi) 24 q) st.data.dmem ∧
      ∀ b ∈ L', ∀ i < b.2, st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
  have hF := h.freePre hW hsub hn
  obtain ⟨σ3, hrt, hl3⟩ := hA.p.rt
  have hstd := free_std hF (ex := []) hrs (hA.p.got hG) hA fun i b z hb => by simp at hb
  have hR := h.freed hW hsub hn hA hstd hx (free7 hrs hG hA.p hA 1 (by decide)) hrt fun b => by rw [hl3]; exact hl b
  refine ⟨σ3, hl3, h.next hsub hR hbs (fun _ hb => by cases hb) fun b hb => .inl (hL b hb), fun b hb i hi => ?_⟩
  exact mine_kept hF.ctx hA hc ((h.blockMine hW (hL b hb).1 hsub (hL b hb).2).2.1 i hi)

/-- **The walk starts again at the same directive**, with another state `σ'` of the runtime: `B` has the first regions
of `c`, and its registers, words and labels. -/
theorem again_same {c B : Cut2} {g1 : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {σ' : RtState} {len : Nat}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hrs : c.rs = rs1 ++ [(57, 8)]) (hG : GotG { m0 with dmem := d } g1)
    (hA : At2 k { m0 with dmem := d } 608 (Out 608 [] σv S { m0 with dmem := d }) (Hp σv { m0 with dmem := d }) c
      (FreeG rt σv { m0 with dmem := d } g1 l) g st (rtRel σv.own))
    (hC0 : Ctx 608 S [] σv { m0 with dmem := d }) (hC : Ctx 608 S [] σ' { m0 with dmem := st.data.dmem })
    (hgr : ∀ r ∈ gl ps len m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σ' S { m0 with dmem := st.data.dmem } (off r.1 i))
    (hres : GotApart (reg m0 .rdi) 24) (hro7 : ∀ r < 7, r ∈ c.ro → r ∈ B.ro)
    (hB : B.rs = rs1 ∨ B.rs = rs1 ++ [(57, 8)] ∧ B.ro = [2, 3, 4, 5, 6, 7]) (hi : B.i = c.i) (hbn : B.born = [])
    (hv : B.vregs = []) (hbd : B.bounds = []) (hal : ∀ q ∈ B.aliases, q = (.ptr 0 616, 6, 0))
    (hr : ∀ p ∈ B.regs, ∃ y, c.S.reg p.1 = some y ∧ symOk [] p.2 = true ∧
      y.eval (c.envAt k g st.data) = p.2.eval (c.envAt k g st.data))
    (hw : ∀ w ∈ B.words, w ∈ c.words ∧ w.r < B.rs.length ∧ symOk [] w.v = true)
    (hlb : ∀ p ∈ B.labels, c.S.labels.lookup p.1 = some p.2 ∧ p.2 < B.rs.length)
    (h608 : (⟨0, 608, 8, .var 16⟩ : Write) ∈ c.words) (hq : Q g st.data) :
    At2 k { m0 with dmem := st.data.dmem } 608 (Out 608 [] σ' S { m0 with dmem := st.data.dmem })
      (Hp σ' { m0 with dmem := st.data.dmem }) B Q g st (rtRel σ'.own) := by
  have hc7 : c.rs.take 7 = rs1 := by rw [hrs]; rfl
  have hB7 : B.rs.take 7 = rs1 := by rcases hB with h | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hrg := free7 hrs hG hA.p hA
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 (m0 := { m0 with dmem := d }) hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h57 : g 57 = gotAddr "free" := (hA.p.got hG).g57
  have hb : ∀ r < B.rs.length, (B.envAt k g st.data).base r = (c.envAt k g st.data).base r := fun r hr => by
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact base7 hc7 hB7 (fun _ _ => rfl) h7
    · rcases hB with h | ⟨h, -⟩
      · rw [h] at hr
        exact absurd hr (by simp [rs1, rs0]; omega)
      · have e : B.rs = c.rs := h.trans hrs.symm
        have e' : (B.envAt k g st.data).regions = (c.envAt k g st.data).regions := by
          show B.rs.map _ = c.rs.map _
          rw [e]
        have hlt : r < (c.envAt k g st.data).regions.length := by
          show r < (c.rs.map _).length
          rw [List.length_map, ← e]
          exact hr
        have h1 := List.getElem?_eq_getElem hlt
        exact (Env.base_eq (by rw [e']; exact h1)).trans (Env.base_eq h1).symm
  have hb7 : ∀ r < 7, (B.envAt k g st.data).base r = (c.envAt k g st.data).base r := fun r hr =>
    base7 hc7 hB7 (fun _ _ => rfl) hr
  have b0 : (c.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq (n := 616) (by
    show (c.regions g)[0]? = _
    rw [hrg 0 (by decide)]; rfl)
  have b6 : (c.envAt k g st.data).base 6 = off (rspOf m0) 8 := Env.base_eq (n := 8) (by
    show (c.regions g)[6]? = _
    rw [hrg 6 (by decide)]; rfl)
  have hev : ∀ y, symOk [] y = true → y.eval (B.envAt k g st.data) = y.eval (c.envAt k g st.data) := fun y hy =>
    symOk_eval hy (fun _ _ => rfl) hb7
  refine again (m0 := { m0 with dmem := d }) (d := st.data.dmem) hA hc7 rfl (by rw [hi]; exact hA.pc) hB7 hbn hro7
    (fun _ _ => rfl) (fun i hi => ?_) (held7 hC hgr hrg) (fun r h7 b z hz => ?_)
    (Cut2.match_of (fun p hp => ?_) (fun w hw' i hi => ?_) (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => by rw [hv] at hp; cases hp) (fun p hp => by rw [hbd] at hp; cases hp)) hq
  · have hk := hA.m.known ⟨0, 608, 8, .var 16⟩ h608 i hi
    have hk : st.data.dmem.get? ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 (608 + i)) =
      some (NativeRustcX64.Sym.byteOf (g 16) i) := hk
    rw [b0, ← addr_add, BitVec.sub_add_cancel, hA.fixed.ret] at hk
    refine Eq.trans hk (get?_of_word (d := d) (a := rspOf m0) (fun j hj => ?_) hi).symm
    refine (stack_ok (m0 := { m0 with dmem := d }) hC0 (a := rspOf m0 + BitVec.ofNat 64 j) ?_).1
    obtain ⟨hS0, hS1⟩ := hC.stack
    have hS0 : S ≤ (rspOf m0).toNat := hS0
    have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hS1
    have hlo := rsp_sub (x := rspOf m0) hS0
    have hat := Sym.toNat_add_ofNat (rspOf m0) j (by omega)
    show InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) _
    rw [inRange_iff (by omega)]
    omega
  · rcases hB with h | ⟨h, hro⟩
    · have := (List.getElem?_eq_some_iff.mp hz).1
      have : r < (B.rs.map fun p : Nat × Nat => (g p.1, p.2)).length := this
      rw [h] at this
      exact absurd this (by simp [rs1, rs0]; omega)
    · exact slot7 hC hgr hres h hro h17 h5 h57 r h7 b z hz
  · obtain ⟨y, h1, h2, h3⟩ := hr p hp
    exact ((hA.m.regs p.1 y h1).trans h3).trans (hev _ h2).symm
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    have := hA.m.known w h1 i hi
    have e1 := hb w.r h2
    have e2 := hev _ h3
    show st.data.dmem.get? ((B.envAt k g st.data).base w.r + _) = some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g st.data)) i)
    rw [e1, e2]
    exact this
  · obtain ⟨h1, h2⟩ := hlb p hp
    exact (hb _ h2).trans (hA.m.labels _ _ h1)
  · obtain rfl := hal p hp
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 616 = (B.envAt k g st.data).base 6 + BitVec.ofInt 64 0
    rw [hb7 0 (by decide), hb7 6 (by decide), b0, b6,
      show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
    exact (BitVec.add_zero _).symm

namespace RbSite
variable (h : RbSite k rt S σ0 T pool wp cell sc N start deep maxG nl n lane msg ps m0 L cap cs g st1 σ)
include h

/-- The ghosts of the GOT slots and of the stack argument at 583. -/
theorem got : g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" ∧ g 20 = off (rspOf m0) 8 := by
  have hc : Std1 nT = true := by decide +kernel
  have e4 := region1_eq h.cut hc (i := 4) (by decide)
  have e5 := region1_eq h.cut hc (i := 5) (by decide)
  have e6 := region1_eq h.cut hc (i := 6) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have : some (g 18, 8) = some (gotAddr "malloc", 8) := e4
    exact congrArg Prod.fst (Option.some.inj this)
  · have : some (g 19, 8) = some (gotAddr "memcpy", 8) := e5
    exact congrArg Prod.fst (Option.some.inj this)
  · have : some (g 20, 8) = some (off (rspOf m0) 8, 8) := e6
    exact congrArg Prod.fst (Option.some.inj this)

/-- The blocks at 583 are pairwise different. -/
theorem nodup : (rbL ps N deep n L g).Nodup := by
  have hla := h.site.since.disp.1.2.1
  refine List.Pairwise.imp_of_mem ?_ h.rebT.blks.apart
  rintro a b ha hb hab rfl
  have := (hla.2.2 a (h.site.live a ha)).2.2.2.2.1
  unfold Apart at hab
  omega

/-- **At 729**, from a walk that starts there: `bl` are the blocks that will be freed. -/
theorem at729 (R : RunEnd (h.site.call (2 ^ (N - deep) / 8)) (rbX N start deep maxG nl n msg ps m0 cs ev tb g) k
      st1.data st) {σ2 : RtState} {ls2 : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop}
    (h2 : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (rbL ps N deep n L g) σ2 ls2 bs W st.data.dmem)
    {bl : List (BitVec 64 × Nat)}
    (hF : FreePre rt S (own2 σ2 bl) σ2 { m0 with dmem := st.data.dmem } ps msg.length bl) :
    At2 k { m0 with dmem := st.data.dmem } 608 (Out 608 [] (own2 σ2 bl) S { m0 with dmem := st.data.dmem })
      (Hp (own2 σ2 bl) { m0 with dmem := st.data.dmem }) fA
      (FreeG rt (own2 σ2 bl) { m0 with dmem := st.data.dmem } (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) σ2.live) (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st (rtRel (own2 σ2 bl).own) := by
  have hc : Std1 nT = true := by decide +kernel
  have hC := h.site.ctx
  have hres := (h.reb.toArmPre.apart (reg m0 .rdi, 24) List.mem_cons_self).2.2
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 h.cut
  have h5 : g 5 = reg m0 .rdi := h.cut.fixed.regs .rdi
  have hg : ∀ j ≤ 20, gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g j = g j := fun j hj => by
    unfold gF
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hb : ∀ r < 7, (fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base r = (nT.envAt k g st1.data).base r := fun r hr =>
    base7 rfl rfl hg hr
  have hoff : ∀ i, 8 ≤ i → i < 616 → offRun i = true → st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 +
      BitVec.ofNat 64 i) = st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := fun i h1 h2 h3 => by
    refine R.ended.frame i h1 h2 ?_
    have h3 := List.all_eq_true.mp h3
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · simpa using h3 w (List.mem_append_left _ hw)
    · simpa using h3 w (List.mem_append_right _ hw)
  have hG := hF.ground
  have b0 : (nT.envAt k g st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq (by
    show (nT.regions g)[0]? = some (_, 616)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b4 : (nT.envAt k g st1.data).base 4 = gotAddr "malloc" := Env.base_eq (by
    show (nT.regions g)[4]? = some (_, 8)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b5 : (nT.envAt k g st1.data).base 5 = gotAddr "memcpy" := Env.base_eq (by
    show (nT.regions g)[5]? = some (_, 8)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b7 : (fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base 7 = gotAddr "free" := Env.base_eq (n := 8) rfl
  refine again h.cut (by decide) rfl R.pc (by decide) rfl (by decide) hg (fun i hi => ?_)
    (held7 hF.ctx hG fun i hi => region1_eq h.cut hc hi)
    (slot7 hF.ctx hG hres rfl rfl ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5) rfl)
    (Cut2.match_of (fun p hp => ?_) (words_again [57, 34] [⟨0, 64, 8, .var 34⟩, ⟨0, 320, 8, .lit 9223372036854775800⟩, ⟨7, 0, 8, .label "free"⟩]
      h.cut.m rfl (by decide) (by decide) hg (fun j hj => ?_) (by decide +kernel) (fun w hw hw' i hi => ?_)
      fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => by cases hp) (fun p hp => by cases hp))
    ⟨R.df, fun _ _ _ => rfl, σ2, ⟨h2.since.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩, rfl⟩
  · have := hoff (608 + i) (by omega) (by omega) (by
      have : ∀ i < 8, offRun (608 + i) = true := by decide
      exact this i hi)
    have e : rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (608 + i) = off (rspOf m0) i := by
      rw [← addr_add, BitVec.sub_add_cancel]
    rw [e] at this
    rw [this]
    have hk := h.cut.m.known ⟨0, 608, 8, .var 16⟩ (by decide) i hi
    have hk : st1.data.dmem.get? ((nT.envAt k g st1.data).base 0 + BitVec.ofNat 64 (608 + i)) =
      some (NativeRustcX64.Sym.byteOf (g 16) i) := hk
    rw [b0, e, h.cut.fixed.ret] at hk
    rw [hk]
    refine (get?_of_word (fun j hj => ?_) hi).symm
    refine (stack_ok hC ?_).1
    obtain ⟨hS0, hS1⟩ := hC.stack
    have hlo := rsp_sub (x := rspOf m0) hS0
    have hat := Sym.toNat_add_ofNat (rspOf m0) j (by omega)
    show InRange _ _ _
    rw [inRange_iff (by omega)]
    omega
  · have hr := h.cut.m.regs
    simp only [fA, fc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    have e2 : (Sym.ptr 2 0).eval (nT.envAt k g st1.data) = (Sym.ptr 2 0).eval (fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data) := by
      show (nT.envAt k g st1.data).base 2 + _ = (fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base 2 + _
      rw [hb 2 (by decide)]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = (fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base 0 + BitVec.ofInt 64 8
      rw [hb 0 (by decide), b0]
      exact R.rsp
    · exact R.rbp.trans (hr .rbp (.var 59) rfl)
    · exact (R.r12.trans (hr .r12 (.ptr 2 0) rfl)).trans e2
    · exact R.rcx.trans (hr .r14 (.var 55) rfl)
    · exact (R.r14.trans (hr .r12 (.ptr 2 0) rfl)).trans e2
  · unfold gF
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [ite_eq_right hj.1, ite_eq_right hj.2]
  · have hck : ∀ w ∈ fA.words, w ∈ nT.words → (w.r = 0 ∧ ((List.range w.n).all fun i => decide (8 ≤ w.off + i) &&
        decide (w.off + i < 616) && offRun (w.off + i)) = true) ∨ (w.r = 4 ∧ w.off = 0 ∧ w.n = 8) ∨
        (w.r = 5 ∧ w.off = 0 ∧ w.n = 8) := by decide +kernel
    have hg0 := h.site.since.disp.1.2.2
    have hg2 := h2.since.disp.1.2.2
    rcases hck w hw hw' with ⟨e, hk⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩
    · have hk := List.all_eq_true.mp hk i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      rw [e, b0]
      exact hoff _ hk.1.1 hk.1.2 hk.2
    · rw [e, b4, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
    · rw [e, b5, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have hb15 := ProverAsm.Bus.X64.LayoutOf.Body.byte_of_wordAt R.task hi
      show st.data.dmem.get? ((fA.envAt k _ st.data).base 0 + BitVec.ofNat 64 (64 + i)) = _
      rw [hb 0 (by decide), b0, ← addr_add]
      exact hb15
    · show st.data.dmem.get? ((fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base 0 + BitVec.ofNat 64 (320 + i)) = _
      have hr : reg st1.data .r15 = (Sym.lit 9223372036854775800).eval (nT.envAt k g st1.data) :=
        h.cut.m.regs .r15 _ rfl
      have hb15 := ProverAsm.Bus.X64.LayoutOf.Body.byte_of_wordAt R.r15 hi
      rw [hr] at hb15
      rw [hb 0 (by decide), b0, ← addr_add]
      exact hb15
    · show st.data.dmem.get? ((fA.envAt k (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) st.data).base 7 + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.label! "free").toBitVec i)
      rw [b7, Nat.zero_add]
      exact GotSlots.byte h2.since.disp.1.2.2 (by simp [runtimeSyms]) hi
  · simp only [fA, fc, labs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hb 4 (by decide)).trans b4
    · exact (hb 5 (by decide)).trans b5
    · exact b7
  · obtain rfl := List.mem_singleton.mp hp
    exact free_arg (m := { m0 with dmem := st.data.dmem }) (ex := []) rfl ((hg 17 (by decide)).trans h17)
      ((hg 20 (by decide)).trans h.got.2.2)

/-- **From 729 to 756.** -/
theorem after (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hnt : 2 ^ (N - deep) / 8 ≤ 2 ^ 62)
    (R : RunEnd (h.site.call (2 ^ (N - deep) / 8)) (rbX N start deep maxG nl n msg ps m0 cs ev tb g) k st1.data st) :
    Eventually (step1 Host.exe) (fun st' => ∃ σ4 ls2 W2 g',
      AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0
        [(g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)] σ4 ls2
        [(g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)] W2 st'.data.dmem ∧
      At2 k { m0 with dmem := st'.data.dmem } 608 (Out 608 [] σ4 S { m0 with dmem := st'.data.dmem })
        (Hp σ4 { m0 with dmem := st'.data.dmem }) zA (fun g' d => d.df = false ∧ g' 34 = sc.tbs 0 + addrOf inTaskDtpoffLabel ∧
          ∀ j < 62, j ≠ 33 → j ≠ 34 → j ≠ 57 → g' j = g j) g' st'
        (rtRel σ4.own) ∧
      ∀ i < 8 * totOf (subsOf ps (N - deep)).length n (N - deep),
        st'.data.dmem.get? (g 54 + BitVec.ofNat 64 i) = st.data.dmem.get? (g 54 + BitVec.ofNat 64 i)) st := by
  have hW := h.reb.toArmPre
  have hO : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
      ∃ b ∈ rbL ps N deep n L g, InRange b.1 b.2 q := out_mem
  obtain ⟨σ2, ls2, h2, hk2⟩ := h.site.ended hnt (X := runSite) (by decide) hO (fun i h1 h2 => by
    have : ∀ i < 8, offRun (608 + i) = true := by decide
    have h3 := List.all_eq_true.mp (this (i - 608) (by omega))
    rw [show 608 + (i - 608) = i by omega] at h3
    exact ⟨fun w hw => by simpa using h3 w (List.mem_append_left _ hw),
      fun w hw => by simpa using h3 w (List.mem_append_right _ hw)⟩) R.ended
  have hnd := h.nodup
  have hperm : (rbL ps N deep n L g).Perm ((g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) ::
      (g 41, 48 * cap) :: (g 24, 8 * ps.length) :: cs.map Coset.blk) := h.rebT.perm.cons _
  have hnd' := hperm.nodup_iff.mp hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, n7⟩ := hnd'
  have mem : ∀ {b}, b ∈ (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) ::
      (g 41, 48 * cap) :: (g 24, 8 * ps.length) :: cs.map Coset.blk → b ∈ rbL ps N deep n L g := fun hb =>
    hperm.mem_iff.mpr hb
  have mB := mem List.mem_cons_self
  have mR := mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have mS := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mC : ∀ b ∈ cs.map Coset.blk, b ∈ rbL ps N deep n L g := fun b hb =>
    mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
  -- the blocks of the sub-blocks' rows
  have F1 := h2.freePre hW mC n7
  have hGg : GotG { m0 with dmem := st.data.dmem } (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) := ⟨h.got.1, h.got.2.1, h.got.2.2, rfl⟩
  have A1 := h.at729 R h2 F1
  have hla2 := h2.since.disp.1.2.1
  obtain ⟨r1, r2, r3⟩ := h2.blockMine hW mR mC n5
  have r1 : NoWrap (g 41) (48 * cap) := r1
  have r3 : Apart (g 41) (48 * cap) (reg m0 .rdi) 24 := r3
  have hcap := h.rebT.len
  have hle : 48 * cs.length ≤ 48 * cap := Nat.mul_le_mul_left _ hcap
  have RP : RecPre S (own2 σ2 (cs.map Coset.blk)) { m0 with dmem := st.data.dmem } (g 41) (deep - start)
      (subsOf ps (N - deep)) cs :=
    { nw := by unfold NoWrap at r1 ⊢; omega
      mine := fun i hi => r2 i (by omega)
      res := by
        show Apart (g 41) (48 * cs.length) (reg m0 .rdi) 24
        unfold Apart at r3 ⊢
        omega
      recs := fun j hj u hu => ProverAsm.Bus.X64.UsizeAt.of_eq (h.rebT.recs j hj u hu) fun i hi => by
        have hin : InRange (g 41) (48 * cap) (off (off (g 41) (48 * j)) (8 * u) + BitVec.ofNat 64 i) := by
          simp only [off, addr_add]
          exact inRange_ofNat (by omega) (by unfold NoWrap at r1; omega)
        refine hk2 _ ⟨_, mR, hin⟩ fun ho => ?_
        exact live_not_both hla2 (h2.live _ mR) (h2.live _ mB) (fun he => n1 he.symm) hin (out_in _ ho)
      pos := fun x hx => by
        have hm := hla2.2.2 x.blk (h2.live _ (mC _ (List.mem_map_of_mem hx)))
        have h1 : 0 < 8 * x.r := hm.2.2.2.2.1
        have h2 : 8 * x.r < 2 ^ 64 := by
          have : 8 * x.r < 2 ^ 61 := hm.2.2.2.1
          omega
        omega }
  refine (frees_run F1 RP rfl hp hfree hSr hGg rfl (h.rebT.g52) A1).bind fun st2 ⟨g2, A2⟩ => ?_
  have hnl := live_nodup hla2
  have hlen : (cs.map Coset.blk).take cs.length = cs.map Coset.blk := by
    rw [← List.length_map (f := Coset.blk), List.take_length]
  obtain ⟨σ3, hl3, h3, hk3⟩ := frees_site h2 hW mC n7 (L' := [(g 41, 48 * cap),
      (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)]) rfl hGg A2
    (by decide +kernel) (by decide +kernel) (fun b => by
      unfold liveAt
      rw [hlen]
      exact mem_eraseAll _ hnl) (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨mR, n5⟩
      · exact ⟨mB, n3⟩
      · exact ⟨mS, n6⟩) (fun b hb hnb => by
      have := hperm.mem_iff.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto)
  -- the block of the records
  have mR3 : ∀ b ∈ [(g 41, 48 * cap)], b ∈ [(g 41, 48 * cap),
      (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)] := fun b hb => by
    rw [List.mem_singleton.mp hb]; exact List.mem_cons_self
  have n1' := List.nodup_singleton (g 41, 48 * cap)
  have F2 := h3.freePre hW mR3 n1'
  have hres := (hW.apart (reg m0 .rdi, 24) List.mem_cons_self).2.2
  have hg2 := A2.p.got hGg
  have A2' := again_same (B := fE) (Q := FreeG rt (own2 σ3 [(g 41, 48 * cap)]) { m0 with dmem := st2.data.dmem } (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) σ3.live)
    rfl hGg A2 F1.ctx F2.ctx F2.ground hres (by decide) (.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl
    (fun q hq => List.mem_singleton.mp hq) (fun p hp => ⟨p.2, (by decide +kernel : ∀ p ∈ fE.regs, fE.S.reg p.1 = some p.2 ∧
      symOk [] p.2 = true) p hp |>.1, (by decide +kernel : ∀ p ∈ fE.regs, symOk [] p.2 = true) p hp, rfl⟩) (by decide +kernel) (by decide +kernel) (by decide)
    ⟨A2.p.df, A2.p.same, σ3, ⟨h3.since.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩, rfl⟩
  have hGg3 : GotG { m0 with dmem := st2.data.dmem } (gF (sc.tbs 0 + addrOf inTaskDtpoffLabel) g) := ⟨hGg.g18, hGg.g19, hGg.g20, hGg.g57⟩
  have hm3 := h3.since.disp.1.2.1.2.2 _ (h3.live _ List.mem_cons_self)
  refine (recs_run F2 hp hfree hSr hGg3 rfl h.rebT.g42 h.rebT.cap0 (by
    have h1 : 48 * cap < 2 ^ 64 := by have : 48 * cap < 2 ^ 61 := hm3.2.2.2.1; omega
    omega) A2').mono fun st3 ⟨g3, A3⟩ => ?_
  obtain ⟨σ4, hl4, h4, hk4⟩ := frees_site h3 hW mR3 n1' (L' := [
      (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)), (g 24, 8 * ps.length)]) rfl hGg3 A3
    (by decide +kernel) (by decide +kernel) (fun b => mem_eraseAll [_] (live_nodup h3.since.disp.1.2.1)) (fun b hb => by
      refine ⟨List.mem_cons_of_mem _ hb, fun hb' => ?_⟩
      rw [List.mem_singleton.mp hb'] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      exact hb.elim (fun h => n1 h.symm) n4) (fun b hb hnb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hnb ⊢
      tauto)
  have hW4 := h4.armPre hW
  have hC4 := h4.ctxLater (σv := σ4) fun _ => .inl
  have hG4 := h4.ground (σv := σ4) hW fun _ => .inl
  refine ⟨σ4, ls2, _, g3, h4, again_same (B := zA) rfl hGg3 A3 F2.ctx hC4 hG4 hres (by decide) (.inl rfl) rfl rfl rfl
    rfl (fun q hq => List.mem_singleton.mp hq) (fun p hp => by
      simp only [zA, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨.ptr 0 8, rfl, rfl, rfl⟩
      · refine ⟨.var 59, rfl, rfl, ?_⟩
        show g3 59 = g3 21
        rw [A3.p.same 59 (by decide) (by decide), A3.p.same 21 (by decide) (by decide)]
        exact h.rebT.g59.trans (h.fx (by simp [fixR, fixN])).symm
      · exact ⟨.ptr 2 0, rfl, rfl, rfl⟩) (by decide +kernel) (by decide +kernel) (by decide)
    ⟨A3.p.df, A3.p.same 34 (by decide) (by decide), fun j h1 h2 h4 h3 =>
      (A3.p.same j h1 h2).trans ((ite_eq_right h3).trans (ite_eq_right h4))⟩, fun i hi => ?_⟩
  exact (hk4 _ List.mem_cons_self i hi).trans (hk3 _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi)

end RbSite

end

#guard_axioms held7
#guard_axioms slot7
#guard_axioms RbSite.after

end

end ProverAsm.Commit.X64.Rows
