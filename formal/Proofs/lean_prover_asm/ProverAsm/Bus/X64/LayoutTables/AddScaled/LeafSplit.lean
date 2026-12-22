module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafInv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the full leaf's split

The key goes in at the edge `i` of a leaf with eleven keys (`ls0`). The code takes a new leaf
(`malloc(544)`, `ls0_step`), stops at `handle_alloc_error` on null, else goes on with the new leaf a
region (`ls1_step`). Until the halves are written the world holds with the new leaf a spare block
(`Full`).

- `world_malloc`: the world and its spare blocks across `malloc` from the frame, the new block one
  more spare block; the world's bytes kept.
- `leaf_same`: a leaf whose writes are on the frame keeps the world's bytes.
- `clone_same`: the key's clone kept by memory that keeps its block.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The world's bytes -/

/-- A byte of `self` or of the world's blocks. -/
def WorldByte (m0 : MachineData) (n : Option Node) (xs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks n ++ xs) a

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}

/-- **`malloc` from the frame**: the world's bytes kept; the result null, or a new block, one more spare
block of the world. -/
theorem world_malloc (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {d d' : MachineData} (hk0 : Kept m0.dmem d.dmem) (hW : World rt σ0 m0 tf σ fc n xs d)
    (hSp : Spare σ0 m0 σ xs d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {σ' : RtState}
    {p : BitVec 64} {sz : Nat} {al : BitVec 64 → Prop} (hal : Allocated rt Sr σ σ' d d' p sz al)
    (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (fun a => ¬WorldByte m0 n xs a) ∧
      (p = 0 ∨ p ≠ 0 ∧ al p ∧ World rt σ0 m0 tf σ' fc n ((p, sz) :: xs) d' ∧
        Spare σ0 m0 σ' ((p, sz) :: xs) d') := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hpost := hal.1
  refine ⟨fun a ha => hpost.2.2.2.1 a fun h => ?_, ?_⟩
  · obtain ⟨hm, ho, hsr⟩ := world_byte hpre hS hk0 hW (not_not.mp ha)
    rcases h with h | h | h | h
    · exact ho h
    · exact hsr (callee_out hC hSr hd h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
  · exact .inl h0
  have hk12 : Kept d.dmem d'.dmem := hpost.1.2
  have hnb : NewBlk σ0 m0 σ' d' p sz := newBlk_of_handed hk0 hW.1.2 hH
  have hxs : ∀ x ∈ xs, NewBlk σ0 m0 σ' d' x.1 x.2 := fun x hx =>
    newBlk_post (hSp x hx) hpost hk12 fun _ _ h => h
  have hdis := hpost.2.2.1.2.1
  unfold LiveDisjoint at hdis
  rw [hlive] at hdis
  obtain ⟨r1, -, h1⟩ := hW.2.2.2.2.1
  have hpw : (formBlocks n ++ ((p, sz) :: xs)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have h2 : ((p, sz) :: ((formBlocks n ++ xs) ++ r1)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((h1.cons _).pairwise_iff fun {_ _} h => apart_symm h).mp hdis
    exact (List.perm_middle.pairwise_iff fun {_ _} h => apart_symm h).mpr
      (h2.sublist ((List.sublist_append_left _ r1).cons_cons _))
  obtain ⟨r, hr⟩ := swapLive_spare hW.2.2.2.2.1
  have hnew : ∀ b ∈ (p, sz) :: xs, NewBlk σ0 m0 σ' d' b.1 b.2 := fun b hb =>
    (List.mem_cons.mp hb).elim (fun e => e ▸ hnb) (hxs b)
  exact .inr ⟨hp0, halign, world_post hpre hSr hk0 hW hd hpost hk12 hdf (G := fun _ => False)
    (fun a h => h.elim) ⟨r, hr, by rw [hlive]; exact hr.cons _⟩ hnew hpw, hnew⟩

/-- **A leaf whose writes are on the frame keeps the world's bytes.** -/
theorem leaf_same (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    (hW : World rt σ0 m0 tf σ fc n xs st.data) :
    SameOutside st.data.dmem st'.data.dmem (fun a => ¬WorldByte m0 n xs a) := by
  have hC := ctx hpre hS
  refine fun a ha => hm.sameOutside_within hA.wf hw a fun hR => ?_
  have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl hR
  exact (world_byte hpre hS hA.kept hW (not_not.mp ha)).2.2 (frame_stack hC hf.1 hf.2)

end

/-- **The key's clone kept** by memory that keeps its block. -/
theorem clone_same {m : List Nat} {xs : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d d' : MachineData}
    (h : Clone m xs g' d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, InRegions xs a → ¬R a) : Clone m xs g' d' := by
  obtain ⟨h29, hcw, hxs, h8, ha⟩ := h
  refine ⟨h29, fun i hi => Clone.usizeAt_congr hs (hcw i hi) fun j hj => hR _ ?_, hxs, h8, ha⟩
  have hm0 : m.length ≠ 0 := by omega
  have hx : (g' 28, 8 * m.length) ∈ xs := by rw [hxs]; simp [Buf.block, hm0]
  exact ⟨_, hx, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)⟩

/-! ## The full leaf -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- The split's ghosts at the full leaf's edge 49: the middle (63), whether the key goes right (64), the
index in the half (62). -/
def SplitG (g' : Nat → BitVec 64) : Prop :=
  (g' 63).toNat = midOld (g' 49).toNat ∧ g' 64 = (if (g' 49).toNat ≤ 5 then 0#64 else 1#64) ∧
    (g' 62).toNat = (if (g' 49).toNat ≤ 5 then (g' 49).toNat else (g' 49).toNat - (midOld (g' 49).toNat + 1))

/-- **The full leaf** `a` (30), its keys `ks`, the key going in at the edge 49 below the parents `cx`
of `self`'s tree `T`: the world with the spare blocks `ys` besides the clone's. -/
def Full (t : Node) (h k : Nat) (kb : Buf) (m : List Nat) (c : E) (T : Node) (cx : Path) (a : BitVec 64)
    (ks : List KV) (ys : List (BitVec 64 × Nat)) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ xs, Got m0 g tg t h k kb m c g' ∧ World rt σ0 m0 tf σ (fk f g k) (some T) (ys ++ xs) d ∧
    Clone m xs g' d ∧ Spare σ0 m0 σ (ys ++ xs) d ∧ Around T m cx (.mk a ks []) ∧ PathShape 0 cx ∧
    g' 30 = a ∧ findKey m ks = ((g' 49).toNat, false) ∧ ks.length = 11 ∧ SplitG g'

/-- `ls1`, `ls2`: after `malloc(544)` (65) for the new leaf: null, or (`ls2`: always) a new block, the
world's spare one. -/
def PLs1 (nonNull : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g' 65 = 0 ∧ nonNull = false) ∨
    (g' 65 ≠ 0 ∧ (g' 65).toNat % 16 = 0 ∧ ∃ t h k kb m c T cx a ks,
      Full rt σ0 m0 f g tf tg t h k kb m c T cx a ks [(g' 65, 544)] g' d)

end

sym_walk wLs0 := run code jt cuts ls0.i ls0.S
sym_walk wLs1 := run code jt cuts ls1.i ls1.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- **`Got` with other ghosts** that agree on its own (22 to 27). -/
theorem got_congr {t : Node} {h k : Nat} {kb : Buf} {m : List Nat} {c : E} {g'' : Nat → BitVec 64}
    (hG : Got m0 g tg t h k kb m c g') (hg : ∀ j, 22 ≤ j → j ≤ 27 → g'' j = g' j) :
    Got m0 g tg t h k kb m c g'' := by
  obtain ⟨hO, hkk, hgk, hus, hlim, hfr, h22⟩ := hG
  refine ⟨hO, hkk, hgk, hus, ?_, ?_, ?_⟩
  · rw [hg 25 (by omega) (by omega), hg 26 (by omega) (by omega), hg 27 (by omega) (by omega)]; exact hlim
  · rw [hg 23 (by omega) (by omega), hg 24 (by omega) (by omega)]; exact hfr
  · rw [hg 22 (by omega) (by omega)]; exact h22

/-- **The full leaf: `malloc(544)`** for the new leaf, on to `ls1`. -/
theorem ls0_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls0 (PLs0 rt σ0 m0 f g tf tg) g' st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls1 (PLs1 rt σ0 m0 f g tf tg false) g'' st') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls0 = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, ⟨⟨σ, xs, hG, hW, hCl, hSp, -, hAr, -, hPS, -, h30⟩, hf, -, -⟩,
    h11, h63, h64, h62⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs0 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hs1 := leaf_same hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hSp1 : Spare σ0 m0 σ xs st1.data := fun x hx => (hSp x hx).kept hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 544 := hm.regs .rdi (.lit 544) (by decide +kernel)
  have hPc := callee_rtPre hC hSr hrsp hk01 hW1.1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, hW1.2.1⟩ rfl (B := ls1) (σ := [])
    (res := [(.rax, 65)]) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (H' := Hp σ0 m0) (P' := PLs1 rt σ0 m0 f g tf tg false)
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  have hpost := hal.1
  have hk12 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  set env := ls0.envAt k g' st.data
  set g'' := gC [] [(.rax, 65)] [] env st2.data
  have g65 : g'' 65 = reg st2.data .rax := rfl
  have hg : ∀ j, j ≠ 65 → g'' j = g' j := fun j hj => by
    rw [show g'' j = _ from gC_gok [] [(.rax, 65)] [] env st2.data j (by simp [exOf]; omega)]; rfl
  refine ⟨CallEff.of_rtpost hpost hk01 (fun a h => (hW1.1.2 a h).elim (fun h => .inl (.inl h)) .inr)
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
      (call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun a h => h.elim) fun r h6 b sz hr => by
        have := regions_lt (B := ls0.toCut) (g' := g') hr
        have : ls0.rs.length = 6 := rfl
        omega),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 65)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  rw [hrdi, show (BitVec.ofNat 64 544).toNat = 544 from rfl] at hal
  obtain ⟨hs2, hcase⟩ := world_malloc hpre hSr hk01 hW1 hSp1 hrsp hal hdf2
  rcases hcase with h0 | ⟨hp0, hal16, hW2, hSp2⟩
  · exact .inl ⟨by rw [g65]; exact h0, rfl⟩
  refine .inr ⟨by rw [g65]; exact hp0, by rw [g65]; exact hal16 4 (by decide) (by decide), t, h, kk, kb, m, c,
    T, cx, a, ks, σ', xs, got_congr hG fun j h1 h2 => hg j (by omega), by rw [g65]; exact hW2, ?_,
    by rw [g65]; exact hSp2, hAr, hPS, by rw [hg 30 (by decide)]; exact h30,
    by rw [hg 49 (by decide)]; exact hf, h11, ?_⟩
  · have hCl' : Clone m xs g'' st.data := by
      unfold Clone; rw [hg 28 (by decide), hg 29 (by decide)]; exact hCl
    have hR : ∀ a, InRegions xs a → WorldByte m0 (some T) xs a := fun a ⟨b, hb, hr⟩ =>
      .inr ⟨b, List.mem_append_right _ hb, hr⟩
    exact clone_same (clone_same hCl' hs1 fun a ha h => h (hR a ha)) hs2 fun a ha h => h (hR a ha)
  · unfold SplitG
    rw [hg 49 (by decide), hg 62 (by decide), hg 63 (by decide), hg 64 (by decide)]
    exact ⟨h63, h64, h62⟩

/-- **After `malloc(544)` for the new leaf**: null stops at `handle_alloc_error`; else `ls2`, the new
leaf and the leaf regions. -/
theorem ls1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls1 (PLs1 rt σ0 m0 f g tf tg false) g' st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls2 (PLs1 rt σ0 m0 f g tf tg true) g'' st') st := by
  have hc : Std0 ls1 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h65 : g' 65 ≠ 0 := fun h0 => by have := (zero_test (.var 65) hcd.1).mpr h0; cases this
  obtain ⟨-, h16, t, h, kk, kb, m, c, T, cx, a, ks, σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ :=
    hA.p.resolve_left fun h => h65 h.1
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hk' : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  have hW' := world_leaf hpre hS hA hc hm (lim := []) (by decide +kernel) rfl hW
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hg : gOf [] (ls1.envAt k g' st.data) = g' := funext fun _ => rfl
  -- the new leaf and the leaf: blocks of the world, apart
  have hnew : (g' 65, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by simp
  have hleaf : (a, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by
    refine List.mem_append_left _ ?_
    show _ ∈ T.blocks
    rw [← hAr.1]
    exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
  have hap : Apart (g' 65) 544 a 544 := by
    have hpw := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544)
      (by show _ ∈ T.blocks; rw [← hAr.1]
          exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self))
      (g' 65, 544) (by simp)
    exact apart_symm hpw
  have e6 : (ls2.regions g')[6]? = some (g' 65, 544) := rfl
  have e7 : (ls2.regions g')[7]? = some (g' 30, 544) := rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := ls2) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) ?_ (fun q hq => by cases hq) ?_ ?_⟩)
  · rw [hg]
    refine fresh_world_rw hpre hS (hA.kept.trans hk') hW' (by decide +kernel) h17 h5 ⟨h18, h19, h20, h21⟩
      (fun r hr b sz hb => ?_) (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)
    · have : r < 8 := by have := regions_lt (B := ls2.toCut) hb; have : ls2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hnew, 0, le_refl _, by simp⟩
      · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hleaf, 0, le_refl _, by simp [h30]⟩
    · have : r < 8 := by have := regions_lt (B := ls2.toCut) hb; have : ls2.rs.length = 8 := rfl; omega
      have : r2 < 8 := by have := regions_lt (B := ls2.toCut) hb2; have : ls2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · obtain rfl : r2 = 7 := by omega
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [h30]; exact hap
      · obtain rfl : r2 = 6 := by omega
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [h30]; exact apart_symm hap
  · intro q hq
    simp only [ls2, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq, hg]
    show (BinOp.apply .add .W64 (g' 63) (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 2))).toNat < 19
    have : (g' 63).toNat ≤ 6 := by rw [hsg.1]; unfold midOld; have := splitIdx_lt (g' 49).toNat; split <;> omega
    rw [triple_toNat (by omega)]
    omega
  · rw [hg]
    have hCl' : Clone m xs g' st'.data := by unfold Clone; rw [hmem]; exact hCl
    exact .inr ⟨h65, h16, t, h, kk, kb, m, c, T, cx, a, ks, σ, xs, hG, hW', hCl',
      fun x hx => (hSp x hx).kept hk', hAr, hPS, h30, hf, h11, hsg⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
