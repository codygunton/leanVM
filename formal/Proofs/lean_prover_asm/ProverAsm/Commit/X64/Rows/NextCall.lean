module

public import ProverAsm.Commit.X64.Rows.Grow
public import ProverAsm.Commit.X64.RebuildNext.Contract

/-!
# `rows`: a call of `next` of `Rebuild::new`'s iterator

`next_held`: a call from a leaf of a cut that writes no block. The item is at offset `oo` of the frame, the iterator at `oi`,
its counter at 248, `g` at 96 and `rows` at 224; the sub-blocks left are in one of the call's live blocks. The call gives
nothing (`NextNo`), or one more block, the newest (`NextYes`); the other blocks keep their bytes. If the allocation fails,
the run is at a stop entry.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.Whir (UsizesAt)
open ProverAsm.Commit.X64.RebuildNext
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The iterator's words, in the frame from `B`: the sub-blocks left at `p`, `l` of them, and the addresses of `g`, of the
counter and of `rows`. -/
structure IterAt (d : DataMem) (B p : BitVec 64) (oi l n0 gg : Nat) : Prop where
  ptr : UsizeAt d (B + BitVec.ofNat 64 oi) p.toNat
  len : UsizeAt d (B + BitVec.ofNat 64 (oi + 8)) l
  g : UsizeAt d (B + BitVec.ofNat 64 (oi + 16)) (B + BitVec.ofNat 64 96).toNat
  cnt : UsizeAt d (B + BitVec.ofNat 64 (oi + 24)) (B + BitVec.ofNat 64 248).toNat
  g' : UsizeAt d (B + BitVec.ofNat 64 (oi + 32)) (B + BitVec.ofNat 64 96).toNat
  rows : UsizeAt d (B + BitVec.ofNat 64 (oi + 40)) (B + BitVec.ofNat 64 224).toNat
  n : UsizeAt d (B + BitVec.ofNat 64 248) n0
  gv : UsizeAt d (B + BitVec.ofNat 64 96) gg
  rv : UsizeAt d (B + BitVec.ofNat 64 224) (2 ^ gg)

/-- **An item**: the run of `r` sub-blocks, its rows in a new block at `q`, and the iterator past it. -/
structure NextYes (d : DataMem) (B p q : BitVec 64) (oo oi n0 gg r : Nat) (rest : List Nat) : Prop where
  run : IsRun gg rest r
  ne : q ≠ 0
  lo : UsizeAt d (B + BitVec.ofNat 64 oo) n0
  hi : UsizeAt d (B + BitVec.ofNat 64 (oo + 8)) (n0 + r)
  coset : UsizeAt d (B + BitVec.ofNat 64 (oo + 16)) (rest.getD 0 0 / 2 ^ gg)
  cap : UsizeAt d (B + BitVec.ofNat 64 (oo + 24)) r
  ptr : UsizeAt d (B + BitVec.ofNat 64 (oo + 32)) q.toNat
  len : UsizeAt d (B + BitVec.ofNat 64 (oo + 40)) r
  it : UsizeAt d (B + BitVec.ofNat 64 oi) (p + BitVec.ofNat 64 (8 * r)).toNat
  itLen : UsizeAt d (B + BitVec.ofNat 64 (oi + 8)) (rest.length - r)
  cnt : UsizeAt d (B + BitVec.ofNat 64 248) (n0 + r)
  vals : UsizesAt d q ((rest.take r).map (· % 2 ^ gg))

section
variable [Host] {k : Nat} {rt : Runtime} {S Sn : Nat} {σ0 : RtState}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {bs : List (BitVec 64 × Nat)}

/-- **A call of `next`**, from a leaf of a cut that writes no block. -/
theorem next_held (hC : Ctx 608 S [] σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hSn : Sn + 608 ≤ S) (hnext : NextSpec rt Sn)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hdf : st.data.df = false) (hb : Blks rt σ0 m0 bs st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call nextLabel i)) {B : Cut2} (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {oo oi : Nat} (ho1 : 104 ≤ oo) (ho2 : oo + 48 ≤ 608)
    (ho3 : oo + 48 ≤ 224 ∨ 256 ≤ oo) (ho4 : 104 ≤ oi) (ho5 : oi + 48 ≤ 608) (ho6 : oi + 48 ≤ 224 ∨ 256 ≤ oi)
    (ho7 : oo + 48 ≤ oi ∨ oi + 48 ≤ oo)
    (hdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 oo)
    (hsi : reg st1.data .rsi = rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 oi)
    {p pb : BitVec 64} {zb op n0 gg : Nat} {rest : List Nat} (hpb : (pb, zb) ∈ bs) (hzb : 0 < zb)
    (hp0 : p = pb + BitVec.ofNat 64 op) (hop : op + 8 * rest.length ≤ zb)
    (hvals : ∀ i (h : i < rest.length), UsizeAt st.data.dmem (p + BitVec.ofNat 64 (8 * i)) rest[i])
    (hgg : gg < 64) (hn0 : n0 + rest.length < 2 ^ 64)
    (hit : IterAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608) p oi rest.length n0 gg)
    {σs : List (Nat × Sym)} {rM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] rM c B 7 Sy lim [(0, oo, oo + 48), (0, oi, oi + 16), (0, 248, 256)] [] = true)
    (hp : B.rs.length ≤ 7) (hl : WriteOk M [1] c lim = true)
    (ht : LimB c (lim ++ [(0, oo, oo + 48), (0, oi, oi + 16), (0, 248, 256)]) = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hal : B.aliases = [(.ptr 0 616, 6, 0)])
    (hgk : ∀ E d, ∀ j ∈ keep7, gC σs [] rM E d j = E.vars j)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ (d2 : MachineData) (g' : Nat → BitVec 64), g' = gC σs [] rM (c.envAt k g st.data) d2 → d2.df = false →
      SameBlks bs st.data.dmem d2.dmem →
      ((rest = [] ∧ UsizeAt d2.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (oo + 24)) (2 ^ 64 - 1) ∧
          Blks rt σ0 m0 bs d2) ∨
        ∃ r q, NextYes d2.dmem (rspOf m0 - BitVec.ofNat 64 608) p q oo oi n0 gg r rest ∧
          Blks rt σ0 m0 ((q, 8 * r) :: bs) d2) → P' g' d2) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' g' st2
      (rtRel σ0.own)) ∨ AllocAbort st2) st1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hw := callOk2_within hok
  have hsame1 := hb.keep hC hA hstd hm hw hl hno
  have hb1 := hb.leaf hC hA hstd hm hw hl fun r hr b z h => by rw [hno r hr] at h; cases h
  have hnew := fun {b} hb {j} hj => hb1.new (b := b) hb (j := j) hj
  have hfr := fun {b} hb {j} hj {o} ho => hb1.not_frame hC (b := b) hb (j := j) hj (o := o) ho
  obtain ⟨σ1, hrt1, hl1, hnb1⟩ := hb1
  have hpl : (pb, zb) ∈ σ1.live := by rw [hl1]; exact List.mem_append_left _ hpb
  have hnwB := (hnb1 _ hpb).2.2.2.1
  have hgotB := hrt1.1.2.2.2.1 _ hpl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hb0 : (c.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
  have h608 := rsp_sub (x := rspOf m0) (n := 608) (by omega)
  have foN : ∀ {j : Nat}, j < 616 → (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 j).toNat =
      (rspOf m0).toNat - 608 + j := fun hj => frame_toNat hC (F := 608) (by omega)
  have hsN : (rspOf st1.data - BitVec.ofNat 64 Sn).toNat = (rspOf m0).toNat - 608 - Sn := by
    rw [hrsp, rsp_sub (by omega), h608]
  -- a block, and a range of the entry's memory that is not the runtime's
  have hapB : ∀ {q : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, scratchRet m0 S (q + BitVec.ofNat 64 i)) →
      Apart pb zb q n := fun hn hq =>
    Term.apart_of_new hzb (fun j hj => hnew hpb hj) hn fun j hj => stack_ok hC (hq j hj)
  have aF : ∀ {o z : Nat}, 0 < z → o + z ≤ 616 →
      Apart pb zb (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) z := fun hz hoz =>
    hapB hz fun j hj => by
      rw [addr_add]
      exact frame_stack hC (frame_in hC (j := _ + j) (by omega)).1 (frame_in hC (j := _ + j) (by omega)).2
  have aS : Apart pb zb (rspOf st1.data - BitVec.ofNat 64 Sn) (Sn + 8) :=
    hapB (by omega) fun j hj => (callee_stack hC hSn hrsp (by unfold scratchRet; exact inRange_lt hj)).1
  have hpN : p.toNat = pb.toNat + op ∨ p.toNat = 0 ∧ rest.length = 0 := by
    unfold NoWrap at hnwB
    dsimp only at hnwB
    rcases Nat.lt_or_ge (pb.toNat + op) (2 ^ 64) with h | h
    · exact .inl (by rw [hp0]; exact toNat_add_ofNat _ _ h)
    · refine .inr ⟨?_, by omega⟩
      rw [hp0, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have sub : ∀ {q : BitVec 64} {n : Nat}, Apart pb zb q n → Apart p (8 * rest.length) q n := fun h => by
    unfold Apart at h ⊢
    omega
  have hnwP : NoWrap p (8 * rest.length) := by
    unfold NoWrap at hnwB ⊢
    dsimp only at hnwB
    omega
  -- the regions of the frame
  have fr : ∀ {o z : Nat}, 0 < z → 8 ≤ o → o + z ≤ 616 →
      OffStack st1.data Sn (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) z ∧
      (∀ i < z, ¬σ1.own (off (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) i)) ∧
      GotApart (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) z := fun {o z} hz h1 h2 => by
    refine ⟨⟨by unfold NoWrap; rw [foN (by omega)]; omega, by unfold Apart; rw [foN (by omega), hsN]; omega⟩,
      fun j hj => ?_, fun l hl j hj hin => ?_⟩
    · rw [off, addr_add]
      exact frame_not_own hC hrt1 (frame_in hC (j := o + j) (by omega)).1 (frame_in hC (j := o + j) (by omega)).2
    · obtain ⟨t, ht, he⟩ := InRange.exists hin
      refine hC.got l hl j hj ?_
      rw [he, addr_add]
      exact frame_stack hC (frame_in hC (j := o + t) (by omega)).1 (frame_in hC (j := o + t) (by omega)).2
  have ff : ∀ {o z o' z' : Nat}, o < 616 → o' < 616 → (o + z ≤ o' ∨ o' + z' ≤ o) →
      Apart (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) z
        (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o') z' := fun h1 h2 h => by
    unfold Apart
    rw [foN h1, foN h2]
    omega
  let a : NextArgs :=
    { out := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 oo, it := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 oi
      p := p, subs := rest, pn := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 248, n0 := n0
      pg := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 96
      pg' := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 96
      pr := rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 224, g := gg }
  have hPre : NextPre rt Sn σ1 a st1.data := by
    refine ⟨callee_rtPre_rt hC hSn hrsp hk0 hrt1, .of_sub h16 hrsp (by decide) ((df_leaf hm).trans hdf), hdi, hsi,
      fun j hj => ?_, hit.ptr, ?_, ?_, ?_, ?_, ?_, ⟨hnwP, fun j hj => ?_⟩, hit.n, hit.gv, hit.gv, hit.rv, hgg, hn0, ?_⟩
    · refine hk1 _ ?_
      rw [addr_add]
      have := hA.wf.mapped 0 _ _ hb0 (oo + j) (by omega)
      exact this
    · rw [off, addr_add]; exact hit.len
    · rw [off, addr_add]; exact hit.g
    · rw [off, addr_add]; exact hit.cnt
    · rw [off, addr_add]; exact hit.g'
    · rw [off, addr_add]; exact hit.rows
    · have hj : j < rest.length := hj
      refine UsizeAt.of_eq (hvals j hj) fun u hu => ?_
      show st1.data.dmem.get? (p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 u) =
        st.data.dmem.get? (p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 u)
      rw [hp0, addr_add, addr_add]
      exact hsame1 _ hpb (op + (8 * j + u)) (by dsimp only; omega)
    · refine ⟨⟨fun r hr => ?_, ?_⟩, fun r hr => ?_, fun r hr r' hr' => ?_⟩
      · simp only [NextArgs.rw, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
      · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ff (by omega) (by omega) (by omega)
          · exact ff (by omega) (by omega) (by omega)
        · rw [List.mem_singleton] at hr
          subst hr
          exact ff (by omega) (by omega) (by omega)
      · simp only [NextArgs.ro, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · refine ⟨⟨hnwP, sub aS⟩, fun j hj => ?_, fun l hl j hj hin => ?_⟩
          · have hj : j < 8 * rest.length := hj
            show ¬σ1.own (p + BitVec.ofNat 64 j)
            rw [hp0, addr_add]
            exact ((hnb1 _ hpb).2.2.2.2 (op + j) (by dsimp only; omega)).2
          · obtain ⟨t, ht, he⟩ := InRange.exists hin
            refine hgotB l hl j hj ?_
            have ht : t < 8 * rest.length := ht
            show InRange pb zb _
            rw [he]
            show InRange pb zb (p + BitVec.ofNat 64 t)
            rw [hp0, addr_add]
            exact inRange_lt (by omega)
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
        · exact fr (Nat.succ_pos _) (by omega) (by omega)
      · simp only [NextArgs.rw, List.mem_cons, List.not_mem_nil, or_false] at hr'
        simp only [NextArgs.ro, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rcases hr' with rfl | rfl | rfl
          · exact sub (aF (Nat.succ_pos _) (by omega))
          · exact sub (aF (Nat.succ_pos _) (by omega))
          · exact sub (aF (Nat.succ_pos _) (by omega))
        all_goals
          rcases hr' with rfl | rfl | rfl
          · exact ff (by omega) (by omega) (by omega)
          · exact ff (by omega) (by omega) (by omega)
          · exact ff (by omega) (by omega) (by omega)
  have hlt : ∀ {r : Nat} {b : BitVec 64} {y : Nat}, (c.regions g)[r]? = some (b, y) → r < M := fun {r b y} h => by
    rcases Nat.lt_or_ge r M with h' | h'
    · exact h'
    · rw [hno r h'] at h; cases h
  -- what the call writes of the frame
  have hmem : ∀ x, NextMem a x → ∃ q ∈ [(0, oo, oo + 48), (0, oi, oi + 16), (0, 248, 256)], ∃ j, q.2.1 ≤ j ∧ j < q.2.2 ∧
      j < 608 ∧ q.1 = 0 ∧ x = rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 j := fun x hx => by
    rcases hx with hx | hx | hx
    · obtain ⟨j, hj, rfl⟩ := InRange.exists hx
      exact ⟨_, List.mem_cons_self, oo + j, by dsimp only; omega, by dsimp only; omega, by omega, rfl, addr_add _ _ _⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists hx
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, oi + j, by dsimp only; omega, by dsimp only; omega, by omega,
        rfl, addr_add _ _ _⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists hx
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), 248 + j, by dsimp only; omega,
        by dsimp only; omega, by omega, rfl, addr_add _ _ _⟩
  refine Eventually.mono (At2.callS hA hm hpc (Pc := NextPre rt Sn σ1 a) (hnext σ1 a) hPre hi hok (P' := P')
    (H' := Hp σ0 m0) (Rc := fun x => σ1.own x ∨ scratch st1.data Sn x ∨ False ∨
      (st1.data.dmem.get? x).isNone) ?_) fun st2 h => h.imp_left fun h => ⟨_, h⟩
  intro st2 ⟨hdf2, hhk, hor⟩
  have gk : ∀ q ∈ keep7, gC σs [] rM (c.envAt k g st.data) st2.data q = g q := fun q hq => hgk _ _ q hq
  have key : ∃ σ2, RtPost rt Sn σ1 σ2 (NextMem a) st1.data st2.data ∧ NoGift σ1 σ2 st1.data ∧
      ((rest = [] ∧ UsizeAt st2.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (oo + 24)) (2 ^ 64 - 1) ∧
          σ2 = σ1) ∨
        ∃ r q, NextYes st2.data.dmem (rspOf m0 - BitVec.ofNat 64 608) p q oo oi n0 gg r rest ∧
          σ2.live = (q, 8 * r) :: σ1.live ∧ q.toNat % 8 = 0 ∧
          Handed Sn σ1 σ2 (fun _ => False) st1.data st2.data q (8 * r)) := by
    rcases hor with ⟨h0, h1, h2⟩ | ⟨r, σ2, q, hr, h1, hng, hlv, hfh, hq0, hq8, w0, w8, w16, w24, w32, w40, i0, i8, ic, hv⟩
    · rw [off, addr_add] at h2
      refine ⟨σ1, ⟨h1.1, h1.inv, h1.apart, h1.frame.mono fun x h => ?_, fun _ h => .inl h, h1.got, h1.threads⟩,
        fun _ h => .inl h, .inl ⟨h0, h2, rfl⟩⟩
      refine h.imp_right (Or.imp_right (Or.imp_left fun hx => .inl ?_))
      obtain ⟨j, hj, rfl⟩ := InRange.exists hx
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofNat (by omega) (by decide)
    · rw [off, addr_add] at w8 w16 w24 w32 w40 i8
      exact ⟨σ2, h1, hng, .inr ⟨r, q, ⟨hr, hq0, w0, w8, w16, w24, w32, w40, i0, i8, ic, hv⟩, hlv, hq8, hfh.1⟩⟩
  obtain ⟨σ2, hpost, hgift, hres⟩ := key
  have hown2 : ∀ x, σ2.own x → σ0.own x ∨ Unm m0 x := fun x h =>
    (hgift x h).elim (hrt1.own x) fun h => hk0.isNoneRt h
  have hrt2 : RtOk rt σ0 m0 σ2 st2.data :=
    ⟨⟨hpost.inv, hpost.apart, hpost.got⟩, hown2, hrt1.hole.trans hhk,
      hpost.threads.1.trans hrt1.threads.1, hpost.threads.2.trans hrt1.threads.2⟩
  have hsame2 : SameBlks bs st.data.dmem st2.data.dmem := fun b hb u hu => by
    refine (hpost.frame _ fun h => ?_).trans (hsame1 b hb u hu)
    have hN := (hnb1 b hb).2.2
    rcases h with h | h | h | h
    · exact (hN.2.2 u hu).2 h
    · exact newBlk_not_stack hC hN hu (callee_out hC hSn hrsp h).2.2
    · obtain ⟨-, -, j, -, -, h3, -, he⟩ := hmem _ h
      exact hfr hb hu (o := j) (by omega) he
    · have := hN.1 u hu
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hold : bs ⊆ σ2.live := fun b hb => by
    rcases hres with ⟨-, -, rfl⟩ | ⟨r, q, -, hlv, -, -⟩
    · rw [hl1]; exact List.mem_append_left _ hb
    · rw [hlv, hl1]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  have hnb2 : ∀ b ∈ bs, b.1 ≠ 0 ∧ b.1.toNat % 8 = 0 ∧ NewBlk σ0 m0 σ2 st2.data b.1 b.2 := fun b hb => by
    have hm2 := hpost.apart.2.2 _ (hold hb)
    exact ⟨(hnb1 b hb).1, (hnb1 b hb).2.1, hm2.1, hm2.2.1, fun j hj => ⟨hnew hb hj, hpost.apart.1 _ (hold hb) j hj⟩⟩
  have heff : CallEff (c.envAt k g st.data) (Out 608 [] σ0 S m0) m0 B (gC σs [] rM (c.envAt k g st.data) st2.data) 7
      [(0, oo, oo + 48), (0, oi, oi + 16), (0, 248, 256)] (fun x => σ1.own x ∨ scratch st1.data Sn x ∨ False ∨
        (st1.data.dmem.get? x).isNone) st1.data st2.data (rtRel σ0.own) :=
    CallEff.of_rt_give (Gr := fun _ => False) hpost hk0 (fun a h => hrt1.own a h) (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSn hrsp h).1) (fun x h => .inl (by
        obtain ⟨q, hq, j, h1, h2, h3, h4, rfl⟩ := hmem x h
        refine ⟨q, hq, _, 616, by rw [h4]; exact hb0, ?_, ?_⟩ <;> (rw [foN (by omega), h608]; omega)))
      (fun a h => h.elim) (fun a h => h.elim) (fun r b y hr u hu => hk1 _ (hA.wf.mapped r b y hr u hu))
      fun r b y hr u hu h => by
        rcases h with h | h | h
        · exact reg0_not_own hC hstd hrt1 (hlt hr) hr hu h
        · exact scratch_miss hC hSn hstd hrsp (fun r h5 b y hr => absurd (hlt hr) (by omega)) hr hu h
        · exact h
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none hp, (fun q hq => ?_),
    (by rw [hbd]; exact fun q hq => by cases hq), (fun a h => ?_), hP _ _ rfl hdf2 hsame2 ?_⟩
  · rw [hal] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact alias_arg hB ((fix7 hA hc).kept gk)
  · rw [List.append_assoc] at h
    exact (edge_cov hA hc hB hd (gk 17 (by decide)) ht h).imp_right (Or.imp_right .inl)
  · rcases hres with ⟨h0, h1, rfl⟩ | ⟨r, q, hy, hlv, hq8, hH⟩
    · exact .inl ⟨h0, h1, σ2, hrt2, hl1, hnb2⟩
    · refine .inr ⟨r, q, hy, σ2, hrt2, by rw [hlv, hl1]; rfl, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hy.ne, hq8, newBlk_of_handed_rt hk0 hrt1.2 hH⟩
      · exact hnb2 b hb

end

end

end ProverAsm.Commit.X64.Rows
