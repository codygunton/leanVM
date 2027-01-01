module

public import ProverX64V3Clmul.Execute.Links.Call
public import ProverAsm.Runtime.X64.CallRule

/-!
# `link` (x86-64): the key found, or room made for it

- `find_stage`: from the probe's first group for the key `x`, the machine reaches `x`'s bucket or
  the miss, `x` absent.
- `room_stage`: from the miss, the machine reaches the insert slot's search with room for one more
  entry: `reserve_rehash` called when none is left.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (foldHash32 linksRehashLabel)
open ProverX64V3Clmul.Pool.Fixups (H2At load_eval)

@[expose] public section

/-- **The body's registers**: RSP the frame's offset `8`, the keys `x` and `y`, R9 where kept, the
direction flag clear. -/
structure Body (c : LCtx) (x y : UInt32) (r9 : BitVec 64) (m : MachineData) : Prop where
  rsp : rspOf m = c.F + 8#64
  kR : (reg m c.L.kR).toNat % 2 ^ 32 = x.toNat
  yR : (reg m c.L.yR).toNat % 2 ^ 32 = y.toNat
  r9 : c.L.k9 = true → reg m .r9 = r9
  df : m.df = false

/-- **The table's registers**: R14 `self`, RAX the control bytes, RCX the mask, `hR` the hash of `x`
and `tR` its `h2`. -/
structure TabRegs (c : LCtx) (ctrl : BitVec 64) (g : LinkG) (x : UInt32) (m : MachineData) : Prop
    where
  r14 : reg m .r14 = c.a
  rax : reg m .rax = ctrl
  rcx : reg m .rcx = BitVec.ofNat 64 g.mask
  hR : reg m c.L.hR = BitVec.ofNat 64 (foldHash32 x)
  tR : (reg m c.L.tR).toNat % 256 = (HashTable.h2 (foldHash32 x)).toNat

end

public section

theorem r9_pk {L : Lay} (h : L.k9 = true) : Reg64.r9 ∈ L.pk := by simp [Lay.pk, Lay.k9s, h]
theorem r9_sk {L : Lay} (h : L.k9 = true) : Reg64.r9 ∈ L.sk := by simp [Lay.sk, Lay.k9s, h]
theorem r9_yk {L : Lay} (h : L.k9 = true) : Reg64.r9 ∈ L.yk := by simp [Lay.yk, Lay.k9s, h]

variable {c : LCtx} {x y : UInt32} {r9 ctrl : BitVec 64} {g : LinkG} {m m' : MachineData}

theorem Body.of_same (h : Body c x y r9 m) {ks : List Reg64} (hs : SameR ks m m')
    (hk : c.L.kR ∈ ks) (hy : c.L.yR ∈ ks) (h9 : c.L.k9 = true → Reg64.r9 ∈ ks) :
    Body c x y r9 m' :=
  ⟨hs.rsp.trans h.rsp, by rw [hs.ks _ hk]; exact h.kR, by rw [hs.ks _ hy]; exact h.yR,
    fun e ↦ (hs.ks _ (h9 e)).trans (h.r9 e), hs.df.trans h.df⟩

theorem Body.pk (h : Body c x y r9 m) (hs : SameR c.L.pk m m') : Body c x y r9 m' :=
  h.of_same hs (kR_mem _) (yR_mem _) r9_pk

theorem TabRegs.pk (h : TabRegs c ctrl g x m) (hs : SameR c.L.pk m m') : TabRegs c ctrl g x m' :=
  ⟨hs.r14.trans h.r14, (hs.ks _ (rax_mem _)).trans h.rax, (hs.ks _ (rcx_mem _)).trans h.rcx,
    (hs.ks _ (hR_mem _)).trans h.hR, by rw [hs.ks _ (tR_mem _)]; exact h.tR⟩

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}
  {σ : RtState} {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr}

/-- **The key found, or absent.** -/
theorem find_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo)
    (st : MachineState) (H : LH c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (T : TabRegs c ctrl g x st.data) (hpc : st.pc = Host.addrOf (k + c.L.grp))
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (foldHash32 x)) (hrdx : reg st.data .rdx = 0#64)
    (h2 : H2At (st.data.zmms.get512 .mm0) (HashTable.h2 (foldHash32 x)).toNat)
    (h1 : H2At (st.data.zmms.get512 .mm1) 0xFF) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.dmem = st.data.dmem ∧ Body c x y r9 st'.data ∧
      TabRegs c ctrl g x st'.data ∧
      ((∃ i ≤ g.mask, g.Full i ∧ g.key i = x ∧ st'.pc = Host.addrOf (k + c.L.hit) ∧
          reg st'.data c.L.bR = ctrl - BitVec.ofNat 64 (32 * i)) ∨
        (mp x = none ∧ st'.pc = Host.addrOf (k + c.L.miss)))) st := by
  have hA := H.probeAt G B.rsp T.r14 T.rax T.rcx B.kR h2 h1
  have hrep := rep_segT H.tab.rep
  have hlt : foldHash32 x < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _
  obtain ⟨n, hn, j, hj, hje⟩ := WalkMem.Spread.hasEmpty_of_gen H.tab.gen (foldHash32 x)
  refine (group_loop hp W hA (g.mask + 1) (foldHash32 x &&& g.mask) 0 st hpc (.refl _)
    (by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl) (by rw [hrdx]; rfl)
    ⟨n, hn, j, hj, hje⟩).mono fun st' h ↦ ?_
  rcases h with ⟨i, hi, hpc', hs, hb⟩ | ⟨hi, hpc', hs⟩
  · refine ⟨hs.mem, B.pk hs, T.pk hs, .inl ⟨i, ?_⟩⟩
    have hf : (segT g).find x.toNat = some i := hi
    obtain ⟨p, hpp, j, hj, hh, rfl⟩ := ProverAsm.Model.Segments.RawTable.probe_some _ _ _ _ _ _
      Nat.and_le_right hf
    have hk := (ProverAsm.Model.Segments.RawTable.find_some hrep hf).1
    simp only [ProverAsm.Model.Segments.RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
    have hfb : ((segT g).ctrl (p + j)).toNat < 0x80 := by
      rw [hh.1]; exact ProverAsm.Model.Segments.RawTable.h2_lt _
    exact ⟨Nat.and_le_right, hA.fullOf p hpp j hj hfb, UInt32.toNat_inj.mp hk, hpc', hb⟩
  · refine ⟨hs.mem, B.pk hs, T.pk hs, .inr ⟨?_, hpc'⟩⟩
    have hf : (segT g).find x.toNat = none := hi
    rcases hx : mp x with _ | v
    · rfl
    · obtain ⟨i, hi', -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem hrep
        (k := x.toNat) (v := v) (by rw [natMap_toNat]; exact hx)
      rw [hf] at hi'
      cases hi'

/-- `growth_left`, loaded from `self`. -/
theorem room_eval {F : BitVec 64} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    {st : MachineData} (H : LH c σ st.dmem ctrl g mp lvh) :
    c.L.zRoom.eval (lenv F c.a c.L.sz st rs ro ret) = decide (g.growth = 0) := by
  have hl : (Sym.load 1 (c.L.o + 16) 8).eval (lenv F c.a c.L.sz st rs ro ret) =
      BitVec.ofNat 64 g.growth := load_eval (by
    rw [lenv_base1, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact H.tab.tab.growth)
  have hg := H.growthLt
  show CmpOp.apply .eq .W64 ((Sym.load 1 (c.L.o + 16) 8).eval _) (BitVec.ofNat 64 0) = _
  rw [hl]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hg]
  rfl

/-- **Room made for one more entry**, or a stop of the rehash (`hal`). -/
theorem room_stage {Stp : MachineState → Prop} (hal : ∀ st, Runtime.AllocAbort st → Stp st) (hp : Placed code k)
    (W : Walks code jt cuts c.L) (G : c.Geo)
    (hreh : LinksRehashKept c.rt c.S)
    (st : MachineState) (H : LH c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (T : TabRegs c ctrl g x st.data) (hpc : st.pc = Host.addrOf (k + c.L.miss)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' ctrl' g' lvh',
      LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st'.data ∧
      LH c σ' st'.data.dmem ctrl' g' mp lvh' ∧ 0 < g'.growth ∧ Body c x y r9 st'.data ∧
      TabRegs c ctrl' g' x st'.data ∧ st'.pc = Host.addrOf (k + c.L.slot)) ∨ Stp st') st := by
  have hwfb := W.wf
  simp only [Lay.wfB, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at hwfb
  obtain ⟨⟨⟨⟨csk, csy, csh, cst, csb, csi, cs14, cs15, cs13⟩, -⟩, -⟩, -⟩ := hwfb
  let env := lenv c.F c.a c.L.sz st.data [] [] (Host.addrOf (k + c.L.rehRet)).toBitVec
  have hwf : env.WFRo := lenv_wf (H.base G) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env c.L.plainS st.data := match_body (rs := []) (noSelf := false) trivial B.rsp
    (fun _ ↦ T.r14) trivial trivial trivial trivial
  refine walk_exp hp W.miss hwf ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- No room: `reserve_rehash`.
    have O := OkAt.of hm1 hS
    obtain ⟨hk1, hw1⟩ := ret_writes hwf G.top O
    have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, lenv_base0]; exact ofInt0 _
    have hrdi1 : reg st1.data .rdi = c.hdr := by
      rw [O.rv (.rdi, .ptr 1 c.L.o) List.mem_cons_self]
      show env.base 1 + BitVec.ofInt 64 (c.L.o : Int) = _
      rw [lenv_base1, BitVec.ofInt_natCast]; rfl
    have hdf1 : st1.data.df = false := hm1.df.trans B.df
    obtain ⟨hs1, H1⟩ := H.keep G hk1 fun p hp ↦ hw1 p fun h ↦ hp (ret_wr G h)
    obtain ⟨hlab, hret⟩ := hpc1
    have hpre := H1.tablePre G hrsp1 (.of (by rw [hrsp1]; exact G.al) hdf1) hrdi1
    have hrun := hreh σ ctrl _ _ st1.data hpre
    rw [show st1 = ⟨st1.data, Kraken.label! linksRehashLabel⟩ from by rw [← hlab]]
    refine hrun.bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost, hhole⟩ | hstop
    swap
    · exact .done _ (.inr (hal _ hstop))
    rw [hret] at hpc2
    rw [hrsp1] at hrsp2
    have hdf2 : st2.data.df = false := hpost.1
    have hsv : WalkMem.SavedRegs st1.data st2.data := by
      obtain ⟨-, _, _, _, hrp, -⟩ := hpost
      exact hrp.1.savedRegs
    obtain ⟨σ', ctrl', g', lvh', hs2, H2, hgr⟩ := H1.rehash G hrsp1 hrdi1 hpost hhole
    have hreg : ∀ r ∈ [c.L.kR, c.L.yR, c.L.hR, c.L.tR], calleeSaved r = true →
        reg st2.data r = reg st.data r := fun r hr hcs ↦ (hsv.1 r hcs).trans (O.ks r hr)
    have h142 : reg st2.data .r14 = c.a :=
      (hsv.1 _ cs14).trans ((O.r14 rfl).trans lenv_base1)
    -- The registers reloaded.
    let env2 := lenv c.F c.a c.L.sz st2.data [] []
    have hwf2 : env2.WFRo := lenv_wf (H2.base G) (by simp) (fun i hi ↦ absurd hi (by simp))
    have hm2 : Match env2 c.L.plainS st2.data := match_body (rs := []) (noSelf := false) trivial
      hrsp2 (fun _ ↦ h142) trivial trivial trivial trivial
    refine walk_exp hp W.reh hwf2 (by simp [Lay.rehE, AllOf, Stop.RetOk]) hpc2 hm2
      ⟨fun S hS st3 hm3 _ hpc3 ↦ ?_, trivial⟩
    have O3 := OkAt.of hm3 hS
    have hs3 := leaf_same hwf2 O3 hrsp2 h142
    have hd3 := hs3.mem
    have hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st2.data :=
      hs1.trans H.la H.live hs2
    have hs' : LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st3.data := by
      refine ⟨hs.frame.congr hd3, hs.live, hs.src, fun p h1 h2 ↦ ?_⟩
      rw [hd3]; exact hs.hole p h1 h2
    refine .done _ (.inl ⟨σ', ctrl', g', lvh', hs', hd3 ▸ H2, by omega,
      ⟨hs3.rsp.trans hrsp2, ?_, ?_, fun h9 ↦ ?_, hs3.df.trans hdf2⟩,
      ⟨hs3.r14.trans h142, ?_, ?_, ?_, ?_⟩, hpc3⟩)
    · rw [hs3.ks _ (by simp), hreg _ (by simp) csk]; exact B.kR
    · rw [hs3.ks _ (by simp), hreg _ (by simp) csy]; exact B.yR
    · rw [O3.rv (.r9, .reg .r15) (by simp [h9])]
      show reg st2.data .r15 = _
      refine (hsv.1 _ cs15).trans ?_
      show reg st1.data .r15 = _
      rw [O.rv (.r15, .reg .r9) (by simp [h9])]
      exact B.r9 h9
    · rw [O3.rv (.rax, _) List.mem_cons_self]
      refine (load_eval (v := ctrl'.toNat) ?_).trans (toNat_ofNat_toNat _)
      rw [lenv_base1]; exact H2.tab.tab.ptr
    · rw [O3.rv (.rcx, _) (List.mem_cons_of_mem _ List.mem_cons_self)]
      refine load_eval ?_
      rw [lenv_base1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact H2.tab.tab.mask
    · rw [hs3.ks _ (by simp), hreg _ (by simp) csh]; exact T.hR
    · rw [hs3.ks _ (by simp), hreg _ (by simp) cst]; exact T.tR
  · -- Room.
    have O := OkAt.of hm1 hS
    have hs := leaf_same hwf O B.rsp T.r14
    have hg : ¬ g.growth = 0 := of_decide_eq_false ((room_eval H).symm.trans hc.1)
    have hd := hs.mem
    obtain ⟨hs1, H1⟩ := H.keep (m' := st1.data) G (by rw [hd]; exact fun _ h ↦ h)
      fun p _ ↦ by rw [hd]
    exact .done _ (.inl ⟨σ, ctrl, g, lvh, hs1, H1, by omega, B.pk hs, T.pk hs, hpc1⟩)

end

end ProverX64V3Clmul.Execute.Links
