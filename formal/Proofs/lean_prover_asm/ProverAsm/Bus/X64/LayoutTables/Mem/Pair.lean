module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Mid
public import ProverAsm.Bus.X64.LayoutTables.Mem.W3

/-!
# `Flushes::memory`: `pair`

From `c3` the callees write memory outside the frame: `pair` the `Flushes` and its two old buffers, the drop the
address's tree. The tail's cuts hold the frame alone, so the outer memory grows by those regions (`xsM`, `at_xs`).
`pair`'s precondition at its call (`pair_pre`); the walk from `c3` to `c4` (`c3_step`), where `Paired` holds: the
call's state `d1`, the runtime `σ1` and the records there, the address's copy, and `pair`'s postcondition.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape hasWord usize_has live_pairwise)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_short)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- The regions the tail's callees write besides the runtime's memory and the stack: the `Flushes`, its two old
buffers and the address's tree. -/
abbrev xsM (m0 : MachineData) (bP bL : Buf) (tA : Option Node) : List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 48) :: (bP.block 24 ++ bL.block 24 ++ formBlocks tA)

/-- The address's copy at the frame's 56. -/
abbrev addrAt (m0 : MachineData) : BitVec 64 := off (frB 208 m0 + BitVec.ofNat 64 32) 24

section
variable [Kraken.Labels]

/-- **After `pair`**, at `c4`: the call's state `d1` and the runtime `σ1` there with the records `s` of `c3`
(`rC3`), the bytes the function only reads as at the entry, RSP the frame's base, RDI the `Flushes`, RSI and RDX the
rows; the address's copy; `pair`'s postcondition from `d1`. -/
def Paired (rt : Runtime) (Sr S : Nat) (σ0 : RtState) (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs)
    (tA : Option Node) (vs : Vector FormRs 3) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => ∃ σ1 d1 s, d1.df = false ∧ RtOk rt σ0 m0 σ1 d1 ∧
    σ1.live.Perm (s.blocks (rC3 m0 fA vs) ++ σ0.live) ∧
    (∀ x ∈ s.blocks (rC3 m0 fA vs), NewBlk σ0 m0 σ1 d1 x.1 x.2) ∧ GAt (rC3 m0 fA vs) d1.dmem (frB 208 m0) s ∧
    KeptMine σ0 S m0 d1 ∧ Kept m0.dmem d1.dmem ∧ rspOf d1 = frB 208 m0 ∧ reg d1 .rdi = reg m0 .rdi ∧
    reg d1 .rsi = frB 208 m0 + BitVec.ofNat 64 104 ∧ reg d1 .rdx = frB 208 m0 + BitVec.ofNat 64 152 ∧
    FormAt d1.dmem (addrAt m0) fA tA ∧ PairPost rt Sr σ1 bP bL lP lL d1 d

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **An old buffer's byte is the function's to read.** -/
theorem old_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {x : BitVec 64 × Nat}
    (hx : x ∈ bP.block 24 ++ bL.block 24) {i : Nat} (hi : i < x.2) : Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 i) := by
  have hl := h.2.1.2.2.2.2 x hx
  have hd := List.pairwise_append.mp (pre_disj h).2
  have hst : Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    Tables.apart_symm ((List.pairwise_cons.mp hd.2.1).1 x (List.mem_append_left _ hx))
  exact ⟨hl.2.1 i hi, (pre_rt h).2.2.1.1 x hl.1 i hi, not_scratchRet_of_apart hl.2.2 hst (pre_rt h).1.1
    (pre_rt h).1.2.1 hi, not_inRegions_nil⟩

/-- **A byte of the `Flushes` is the function's to read.** -/
theorem self_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) {i : Nat}
    (hi : i < 48) : Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := rsA_ok h (r := (reg m0 .rdi, 48)) (by simp [rsA])
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **A byte the tail's callees write is the function's to read** until then. -/
theorem xs_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) {a : BitVec 64}
    (ha : InRegions (xsM m0 bP bL tA) a) : Mine [] σ0 S m0 a := by
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
  rcases List.mem_cons.mp hx with rfl | hx
  · exact self_mine h hC hi
  · rcases List.mem_append.mp hx with hx | hx
    · exact old_mine h hx hi
    · exact blks_mine h (List.mem_append_left _ hx) hi

/-- **The tail's context**: the outer memory with the regions the callees write. -/
theorem ctxM (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) :
    Ctx 208 S (xsM m0 bP bL tA) σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha =>
    have hm := xs_mine h (ctx h hS) ha
    ⟨hm.1, hm.2.1, hm.2.2.1⟩

/-- **A cut that holds the frame alone, in the outer memory `xs`**: the regions `xs` are off the stack, so the
frame is apart from them. -/
theorem at_xs (hC : Ctx 208 S [] σ0 m0) {xs : List (BitVec 64 × Nat)}
    (hX : ∀ a, InRegions xs a → ¬scratchRet m0 S a) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 208 (Out 208 [] σ0 S m0) (Hp σ0 m0) c P g st)
    (hrs : c.rs = [(17, 216)]) (hb : c.born = []) :
    At2 k m0 208 (Out 208 xs σ0 S m0) (Hp σ0 m0) c P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame.mono fun a h => ?_, fun r b n hr hnb i hi ho => ?_,
    fun r hr => by rw [hb] at hr; cases hr, hA.p⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (h.imp_right (Or.imp_right fun h => absurd h not_inRegions_nil))))
    · exact .inr (.inr (.inr h))
  · rcases ho with ho | ho | ho
    · exact hA.outer r b n hr hnb i hi (.inl ho)
    · exact hA.outer r b n hr hnb i hi (.inr (.inl ho))
    · rw [Cut.regions_get, hrs] at hr
      match r, hr with
      | 0, hr =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [base17 hA] at ho
        exact hX _ ho (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)

/-- **A cut that holds the frame alone is standard** with `N = 1`. -/
theorem stdT {xs : List (BitVec 64 × Nat)} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 208 (Out 208 xs σ0 S m0) (Hp σ0 m0) c P g st)
    (hrs : c.rs = [(17, 216)]) : StdCut 208 1 [] xs σ0 S m0 c g :=
  ⟨by rw [Cut.regions_get, hrs, ← base17 hA]; rfl, fun i _ _ h0 h1 => absurd h1 (by omega),
    fun _ h => nomatch h, fun _ h => nomatch h⟩

/-- A cut that holds the frame alone has no region from 1 on. -/
theorem regT_none {c : Cut2} (hrs : c.rs = [(17, 216)]) {g : Nat → BitVec 64} {d : MachineData} {r : Nat}
    (hr : 1 ≤ r) : (c.envAt k g d).regions[r]? = none := by
  show (c.regions g)[r]? = none
  rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp; omega)]
  rfl

/-- **The entry's regions `pair` is given**: the `Flushes` and the old buffers, off the entry's stack, data memory,
none of them the runtime's, none empty, pairwise apart. -/
theorem pairRegs_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    (∀ e ∈ (reg m0 .rdi, 48) :: (bP.block 24 ++ bL.block 24), OffStack m0 S e.1 e.2 ∧
      Mapped m0.dmem e.1 e.2 ∧ (∀ i < e.2, ¬σ0.own (off e.1 i)) ∧ 0 < e.2) ∧
    ((reg m0 .rdi, 48) :: (bP.block 24 ++ bL.block 24)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  have hd := pre_disj h
  have hd2 := List.pairwise_append.mp hd.2
  have hmem : ∀ x ∈ bP.block 24 ++ bL.block 24, x ∈ blks0 bP bL tA tv := fun x hx => List.mem_append_left _ hx
  have hpos : ∀ x ∈ bP.block 24 ++ bL.block 24, 0 < x.2 := fun x hx => by
    simp only [Buf.block, List.mem_append] at hx
    rcases hx with hx | hx <;> split at hx <;> simp_all <;> omega
  refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, ?_⟩⟩
  · rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨hmap, hoff, hown⟩ := rsA_ok h (r := (reg m0 .rdi, 48)) (by simp [rsA])
      exact ⟨hoff, hmap, hown, by decide⟩
    · have hl := h.2.1.2.2.2.2 e he
      have hst : Apart e.1 e.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
        Tables.apart_symm ((List.pairwise_cons.mp hd2.2.1).1 e (hmem e he))
      exact ⟨⟨hl.2.2, hst⟩, hl.2.1, fun i hi => (pre_rt h).2.2.1.1 e hl.1 i hi, hpos e he⟩
  · exact hd2.2.2 _ (by simp [rsA]) y (List.mem_cons_of_mem _ (hmem y hy))
  · exact (List.pairwise_append.mp (List.pairwise_cons.mp hd2.2.1).2).1.sublist (List.sublist_append_left _ _)

/-- **`pair`'s precondition at its call**: RSP the frame's base, RDI the `Flushes` as at the entry, RSI and RDX the
rows on the frame. -/
theorem pair_pre (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0)
    (hSr : Sr + 208 ≤ S) {σ1 : RtState} {d1 : MachineData} (hrsp : rspOf d1 = frB 208 m0)
    (hk0 : Kept m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ1 d1) (hkm : KeptMine σ0 S m0 d1)
    (hlive0 : ∀ x ∈ σ0.live, x ∈ σ1.live) (hdf : d1.df = false) (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = frB 208 m0 + BitVec.ofNat 64 104) (hrdx : reg d1 .rdx = frB 208 m0 + BitVec.ofNat 64 152) :
    PairPre rt Sr σ1 bP bL lP lL d1 := by
  obtain ⟨hR, -, -⟩ := frame_callee h hC hSr hrsp hk0 hrt
  obtain ⟨hE, hEp⟩ := pairRegs_ok h
  have hF : Same m0.dmem d1.dmem (reg m0 .rdi) (reg m0 .rdi) 48 := fun i hi => hkm _ (self_mine h hC hi)
  let ws : List (Nat × Nat) := [(104, 24), (152, 24)]
  have hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 208 + 8 ∧ 0 < w.2 := by
    intro w hw
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only <;> omega
  have hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    simp only [ws, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.pairwise_nil, and_true]
    omega
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hC hSr hrsp hrt hk0 hws hwp (bl := []) (fun x hx => nomatch hx)
    (Kept.refl _) List.Pairwise.nil
  have hD := disj_mix hC hSr hrsp hrt hk0 hws hwp (N := []) (fun x hx => nomatch hx) (Kept.refl _)
    List.Pairwise.nil hE hEp
  have hfa : frameAreas 208 m0 ws = [(reg d1 .rsi, 24), (reg d1 .rdx, 24)] := by
    rw [hrsi, hrdx]; rfl
  rw [hfa] at hmapG hno hD
  refine ⟨hR, hdf, ?_, ?_, h.2.1.2.2.1, h.2.1.2.2.2.1, fun b hb => ?_, (hmapG _ (List.mem_cons_self ..)).1,
    (hmapG _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1, ?_, fun p hp => ?_, ?_⟩
  · rw [hrdi]
    exact VecHdrAt.move h.2.1.1 (hF.head (by omega))
  · rw [hrdi]
    exact VecHdrAt.move h.2.1.2.1 (hF.sub (by omega))
  · obtain ⟨hl, hm, hnw⟩ := h.2.1.2.2.2.2 b hb
    exact ⟨hlive0 b hl, fun i hi => hk0 _ (hm i hi), hnw⟩
  · rw [hrdi]
    refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_append]
    omega
  · obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hrdi] at hin
      obtain ⟨-, ⟨hnw, -⟩, -⟩ := rsA_ok h (r := (reg m0 .rdi, 48)) (by simp [rsA])
      rw [inRange_iff hnw] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact mine_not_own hrt (self_mine h hC hi)
    · exact hno _ ⟨_, List.mem_cons_self .., hin⟩
    · exact hno _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hin⟩
  · rw [hrdi]
    exact (h.2.2.2.2.2.2.1.1 (reg m0 .rdi, 48) (by simp)).2

/-- **The address's copy** after a leaf from a cut that knows its words (`addrW`). -/
theorem addr_of_cut (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c P g st) (hstd : RegsOk 208 1 σ0 S m0 c g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : addrW.all (hasWord c Sy) = true) (hg : AddrG m0 g)
    (hkm : KeptMine σ0 S m0 d1) : FormAt d1.dmem (addrAt m0) fA tA := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hu : ∀ w ∈ addrW, UsizeAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 w.off)
      (w.v.eval (c.envAt k g st.data)).toNat := fun w hw' => by
    have hr : w.r = 0 := by
      simp only [addrW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> rfl
    have hoff : w.off + 8 ≤ 216 := by
      simp only [addrW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> decide
    exact usize_has hA hm (List.all_eq_true.mp hw w hw') (by rw [hr]; exact hb0) hoff
  obtain ⟨h22, h23, h24⟩ := hg
  refine (addr_moved h hkm fun j hj => ?_).1
  match j, hj with
  | 0, _ =>
    have := hu ⟨0, 56, 8, .var 22⟩ (by simp [addrW])
    rw [show (Sym.var 22).eval (c.envAt k g st.data) = g 22 from rfl, h22] at this
    exact this
  | 1, _ =>
    have := hu ⟨0, 64, 8, .var 23⟩ (by simp [addrW])
    rw [show (Sym.var 23).eval (c.envAt k g st.data) = g 23 from rfl, h23] at this
    exact this
  | 2, _ =>
    have := hu ⟨0, 72, 8, .var 24⟩ (by simp [addrW])
    rw [show (Sym.var 24).eval (c.envAt k g st.data) = g 24 from rfl, h24] at this
    exact this

/-- **`pair`**, from `c3` to `c4`: the outer memory grows by the `Flushes`, the old buffers and the address's tree;
a failed allocation in `pair` stops. -/
theorem c3_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c3 (Held rt σ0 m0 208 (AddrG m0) (rC3 m0 fA vs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 208 (Out 208 (xsM m0 bP bL tA) σ0 S m0)
      (Hp σ0 m0) c4 (Paired rt Sr S σ0 m0 bP bL lP lL fA tA vs) g' st') st := by
  have hC := ctx h (by omega)
  have hCx := ctxM h (S := S) (by omega)
  have hAx := at_xs hC (fun a ha => (xs_mine h hC ha).2.2.1) hA rfl rfl
  have hstd : StdCut 208 1 [] (xsM m0 bP bL tA) σ0 S m0 c3 g := stdT hAx rfl
  have hstd0 : RegsOk 208 1 σ0 S m0 c3 g := ⟨hstd.frame, fun i _ _ h0 h1 => absurd h1 (by omega)⟩
  refine At2.walk hp hAx (cuts := cuts) (jt := jumpTable code) wC3 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := c3_regs
  have hw := callOk2_within c3_call
  have hF := Held.leaf hC hA hA.p hstd0 (blkIn_short (by decide) (by decide)) hm hw (by decide)
    (by decide +kernel) (by decide)
  have hkm := keptMine_leaf hC hA (by decide) hm hw (by decide)
  have haddr := addr_of_cut h hA hstd0 hm (by decide +kernel) hA.p.2.1 hkm
  obtain ⟨hdf, -, -, σ1, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hreg : ∀ (r : Reg64) (q : Nat), wC3.S0.reg r = some (.ptr 0 q) →
      reg st1.data r = frB 208 m0 + BitVec.ofNat 64 q := fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hrsp : rspOf st1.data = frB 208 m0 := (hreg .rsp 0 hr1).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hr2).trans (hA.fixed.regs .rdi)
  have hrsi := hreg .rsi 104 hr3
  have hrdx := hreg .rdx 152 hr4
  have hlive0 : ∀ x ∈ σ0.live, x ∈ σ1.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_right _ hx)
  have hpre := pair_pre h hC hSr hrsp hk0 hrt hkm hlive0 hdf hrdi hrsi hrdx
  refine Eventually.mono (At2.callS (Stp := AtStop) hAx hm hpc (hpair σ1 bP bL lP lL) hpre rfl (σ := []) (res := [])
    (resM := []) (p := 1) (lim := [(0, 0, 208)]) (clim := []) (cp := []) c3_call
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ InRegions (xsM m0 bP bL tA) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hQ
  obtain ⟨σ2, bP', bL', hpost, -⟩ := id hQ
  refine ⟨gift_eff hCx hSr hAx hstd hk1 hrsp hrt (fun r hr b n hb => by rw [regT_none rfl hr] at hb; cases hb)
    (fun a ha => .inr ?_) hpost, nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    σ1, st1.data, s, (df_leaf hm).trans hdf, hrt, hperm, hnb, hat, hkm, hk0, hrsp, hrdi, hrsi, hrdx, haddr, hQ⟩
  rcases ha with ha | ha
  · rw [hrdi] at ha
    exact ⟨_, List.mem_cons_self .., ha⟩
  · obtain ⟨x, hx, hin⟩ := ha
    exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), hin⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Mem
