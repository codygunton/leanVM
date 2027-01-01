module

public import ProverAsm.Commit.X64.Rows.Blocks
public import ProverAsm.Bus.X64.Kit
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `rows`: the growth of the newest heap block

`grow_mid`: a call of `do_reserve_and_handle` for a full `Vec` whose block is one of the call's live blocks, the newest in
`grow_held`, and whose capacity and pointer are at offset `o` of the frame. The new block has the elements of the old one, and the other
blocks keep their bytes. If the allocation fails, the run is at a stop entry.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (VecHdr)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {pre bs : List (BitVec 64 × Nat)}

/-- A byte of the frame is not a byte of a block. -/
theorem Blks.not_frame (hC : Ctx 608 S [] σ0 m0) {d : MachineData} (h : Blks rt σ0 m0 bs d) {b : BitVec 64 × Nat}
    (hb : b ∈ bs) {j : Nat} (hj : j < b.2) {o : Nat} (ho : o < 616) :
    b.1 + BitVec.ofNat 64 j ≠ rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o := fun he => by
  obtain ⟨h1, h2, -⟩ := frame_ok hC (frame_in hC (j := o) ho).1 (frame_in hC (j := o) ho).2
  rw [← he] at h1 h2
  rcases h.new hb hj with h | h
  · exact h2 h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h1
    cases h1

/-- **The growth of a block**, with `pre` before it and `bs` after it in the list, from a leaf of a cut that writes no block. -/
theorem grow_mid (hC : Ctx 608 S [] σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hSr : Sr + 608 ≤ S) {l : Label} {size : Nat} (hz : 0 < size)
    (hres : ReserveStopFor AllocAbort l size 8 rt Sr)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hdf : st.data.df = false) {p : BitVec 64} {cap : Nat} (hcap : 0 < cap)
    (hb : Blks rt σ0 m0 (pre ++ (p, size * cap) :: bs) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call l i)) {B : Cut2} (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {o : Nat} (h8 : 8 ≤ o) (ho : o + 16 ≤ 608)
    (hdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o)
    (hsi : reg st1.data .rsi = BitVec.ofNat 64 cap) (hdx : 1 ≤ (reg st1.data .rdx).toNat)
    (hfew : cap + (reg st1.data .rdx).toNat < 2 ^ 52)
    (hcx : reg st1.data .rcx = BitVec.ofNat 64 8) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 size)
    (hwc : UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) cap)
    (hwp : UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (o + 8)) p.toNat)
    {σs : List (Nat × Sym)} {a b : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [(0, o, a), (0, o + 8, b)] c B 7 Sy lim [(0, o, o + 16)] [] = true) (hp : B.rs.length ≤ 7)
    (hl : WriteOk M [1] c lim = true) (ht : LimB c (lim ++ [(0, o, o + 16)]) = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hal : B.aliases = [(.ptr 0 616, 6, 0)])
    (hgk : ∀ E d, ∀ j ∈ keep7, gC σs [] [(0, o, a), (0, o + 8, b)] E d j = E.vars j)
    (hga : ∀ E d, gC σs [] [(0, o, a), (0, o + 8, b)] E d a = word d.dmem (E.base 0 + BitVec.ofNat 64 o))
    (hgb : ∀ E d, gC σs [] [(0, o, a), (0, o + 8, b)] E d b = word d.dmem (E.base 0 + BitVec.ofNat 64 (o + 8)))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ (d2 : MachineData) (g' : Nat → BitVec 64),
      g' = gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) d2 → d2.df = false →
      SameBlks (pre ++ bs) st.data.dmem d2.dmem → ∀ cap', cap < cap' → g' a = BitVec.ofNat 64 cap' →
      (∀ j < size * cap, d2.dmem.get? (g' b + BitVec.ofNat 64 j) = st.data.dmem.get? (p + BitVec.ofNat 64 j)) →
      Blks rt σ0 m0 ((g' b, size * cap') :: (pre ++ bs)) d2 → P' g' d2) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' g' st2
      (rtRel σ0.own)) ∨ AllocAbort st2) st1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hw := callOk2_within hok
  have hmem : (p, size * cap) ∈ pre ++ (p, size * cap) :: bs := List.mem_append_right _ List.mem_cons_self
  have hsub : ∀ b ∈ pre ++ bs, b ∈ pre ++ (p, size * cap) :: bs := fun b hb => by
    rcases List.mem_append.mp hb with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hsame1 := hb.keep hC hA hstd hm hw hl hno
  have hb1 := hb.leaf hC hA hstd hm hw hl fun r hr b z h => by rw [hno r hr] at h; cases h
  have hnew := fun {b} hb {j} hj => hb1.new (b := b) hb (j := j) hj
  have hfr := fun {b} hb {j} hj {o} ho => hb1.not_frame hC (b := b) hb (j := j) hj (o := o) ho
  have hap := hb1.apart
  rw [List.pairwise_append, List.pairwise_cons] at hap
  have hapb : ∀ b ∈ pre ++ bs, Apart p (size * cap) b.1 b.2 := fun b hb => by
    rcases List.mem_append.mp hb with h | h
    · have := hap.2.2 b h _ List.mem_cons_self
      unfold Apart at this ⊢
      dsimp only at this ⊢
      omega
    · exact hap.2.1.1 b h
  obtain ⟨σ1, hrt1, hl1, hnb1⟩ := hb1
  have hpl : (p, size * cap) ∈ σ1.live := by rw [hl1]; exact List.mem_append_left _ hmem
  have hlt63 := (hrt1.1.2.1.2.2 _ hpl).2.2.2.1
  dsimp only at hlt63
  have hcz : cap ≤ size * cap := Nat.le_mul_of_pos_left _ hz
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hb0 : (c.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
  have h608 := rsp_sub (x := rspOf m0) (n := 608) (by omega)
  have hoN := frame_toNat hC (F := 608) (j := o) (by omega)
  have hsN : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 608 - Sr := by
    rw [hrsp, rsp_sub (by omega), h608]
  have hcN : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk : (VecHdr.mk (BitVec.ofNat 64 cap) p).block size = [(p, size * cap)] := by
    unfold VecHdr.block
    rw [show (VecHdr.mk (BitVec.ofNat 64 cap) p).cap.toNat = cap from hcN]
    exact ite_eq_right fun h => by
      have h := congrArg BitVec.toNat h
      rw [show (VecHdr.mk (BitVec.ofNat 64 cap) p).cap.toNat = cap from hcN,
        show (0 : BitVec 64).toNat = 0 from rfl] at h
      omega
  have hnwB := (hnb1 _ hmem).2.2.2.1
  -- a block, and memory of the entry that is not the runtime's
  have hapB : ∀ {q : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, scratchRet m0 S (q + BitVec.ofNat 64 i)) →
      Apart p (size * cap) q n := fun hn hq =>
    Term.apart_of_new (Nat.mul_pos hz hcap) (fun j hj => hnew hmem hj) hn fun j hj => stack_ok hC (hq j hj)
  have aH : Apart p (size * cap) (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) 16 :=
    hapB (by decide) fun j hj => by
      rw [addr_add]
      exact frame_stack hC (frame_in hC (j := o + j) (by omega)).1 (frame_in hC (j := o + j) (by omega)).2
  have aS : Apart p (size * cap) (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) :=
    hapB (by omega) fun j hj => (callee_stack hC hSr hrsp (by unfold scratchRet; exact inRange_lt hj)).1
  have hPre : ReservePreFor size 8 true rt Sr σ1 ⟨BitVec.ofNat 64 cap, p⟩ st1.data := by
    refine ⟨.of_sub h16 hrsp (by decide) ((df_leaf hm).trans hdf), callee_rtPre_rt hC hSr hrsp hk0 hrt1, ⟨?_, ?_⟩, ?_, ?_,
      fun _ => ⟨by rw [hcx]; rfl, by
        rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have : size ≤ size * cap := Nat.le_mul_of_pos_right _ hcap
        omega⟩, ?_, ?_, ?_⟩
    · show WordAt st1.data.dmem (reg st1.data .rdi) 8 (BitVec.ofNat 64 cap).toNat
      rw [hdi, hcN]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt hwc
    · show WordAt st1.data.dmem (reg st1.data .rdi + 8#64) 8 p.toNat
      rw [hdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hwp
    · show (reg st1.data .rsi).toNat ≤ (BitVec.ofNat 64 cap).toNat
      rw [hsi]
    · rw [hblk]
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨hpl, (hnb1 _ hmem).2.2.1, hnwB⟩
    · rw [hblk, hdi]
      unfold ProverAsm.Statement.TranscriptTier.stackRegion
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold NoWrap; dsimp only; rw [hoN]; omega
        · unfold NoWrap; dsimp only; rw [hsN]; omega
        · exact hnwB
      · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · unfold Apart; dsimp only; rw [hoN, hsN]; omega
          · unfold Apart at aH ⊢; dsimp only at aH ⊢; omega
        · rw [List.mem_singleton] at hr
          subst hr
          unfold Apart at aS ⊢; dsimp only at aS ⊢; omega
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      dsimp only at hin
      rw [hdi] at hin
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      rw [addr_add]
      exact frame_not_own hC hrt1 (frame_in hC (j := o + j) (by omega)).1 (frame_in hC (j := o + j) (by omega)).2
    · intro l hl i hi hin
      rw [hdi] at hin
      obtain ⟨j, hj, he⟩ := InRange.exists hin
      refine hC.got l hl i hi ?_
      rw [he, addr_add]
      exact frame_stack hC (frame_in hC (j := o + j) (by omega)).1 (frame_in hC (j := o + j) (by omega)).2
  have hlt : ∀ {r : Nat} {b : BitVec 64} {y : Nat}, (c.regions g)[r]? = some (b, y) → r < M := fun {r b y} h => by
    rcases Nat.lt_or_ge r M with h' | h'
    · exact h'
    · rw [hno r h'] at h; cases h
  have hold : ∀ {x : BitVec 64}, ProverAsm.Statement.TranscriptTier.InRegions [(p, size * cap)] x →
      InRange p (size * cap) x := fun ⟨r, hr, hx⟩ => by rw [List.mem_singleton.mp hr] at hx; exact hx
  have holdN : ∀ {x : BitVec 64}, InRange p (size * cap) x → σ0.own x ∨ Unm m0 x := fun hx => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hx
    exact hnew hmem hj
  refine Eventually.mono (At2.callS hA hm hpc
    (Pc := fun m => ReservePreFor size 8 true rt Sr σ1 ⟨BitVec.ofNat 64 cap, p⟩ m ∧
      (BitVec.ofNat 64 cap).toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat ∧
      (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 52)
    (fun m hm => hres σ1 ⟨BitVec.ofNat 64 cap, p⟩ m hm.1 hm.2.1 hm.2.2)
    ⟨hPre, by rw [hsi]; exact Nat.le_add_right _ _, by rw [hsi, hcN]; exact hfew⟩ hi hok (P' := P')
    (H' := Hp σ0 m0) (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ InRange p (size * cap) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => h.imp_left fun h => ⟨_, h⟩
  intro st2 ⟨σ2, h', hpost, hraw, hroom, hcap', hp8', hbl', hby, hlive, hmv, hnoO, _, hhk, hdf2⟩
  have gk : ∀ q ∈ keep7, gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) st2.data q = g q := fun q hq =>
    hgk _ _ q hq
  have ha' := hga (c.envAt k g st.data) st2.data
  have hb' := hgb (c.envAt k g st.data) st2.data
  rw [Env.base_eq hb0] at ha' hb'
  rw [hblk] at hpost hlive hmv
  rw [hdi] at hraw hnoO hpost
  rw [hsi, hcN] at hroom hby
  dsimp only at hby
  have hcap2 : cap < h'.cap.toNat := by omega
  have hblk' : h'.block size = [(h'.ptr, size * h'.cap.toNat)] := by
    unfold VecHdr.block
    exact ite_eq_right fun h => by rw [h] at hcap2; exact absurd hcap2 (Nat.not_lt_zero _)
  rw [hblk'] at hlive hmv hbl'
  have ea : gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) st2.data a = BitVec.ofNat 64 h'.cap.toNat := by
    rw [ha']; exact word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.1 h'.cap.isLt)
  have eb : gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) st2.data b = h'.ptr := by
    have h2 := hraw.2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at h2
    rw [hb', word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h2 h'.ptr.isLt), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hlive' : σ2.live = (h'.ptr, size * h'.cap.toNat) :: (pre ++ bs) ++ σ0.live := by
    rw [hlive, hl1]
    have hnp : (p, size * cap) ∉ pre := fun h => by
      have := hapb _ (List.mem_append_left _ h)
      have := Nat.mul_pos hz hcap
      unfold Apart at *
      dsimp only at *
      omega
    show (h'.ptr, size * h'.cap.toNat) :: List.erase (pre ++ (p, size * cap) :: bs ++ σ0.live) (p, size * cap) = _
    rw [List.append_assoc, List.cons_append, List.erase_append_right _ hnp, List.erase_cons_head, List.cons_append, List.append_assoc]
  have hrt2 : RtOk rt σ0 m0 σ2 st2.data := by
    refine ⟨⟨hpost.inv, hpost.apart, hpost.got⟩, fun a h => ?_, hrt1.hole.trans hhk,
      hpost.threads.1.trans hrt1.threads.1, hpost.threads.2.trans hrt1.threads.2⟩
    rcases hpost.owns a h with h' | h' | h' | h'
    · exact hrt1.own a h'
    · exact hk0.isNoneRt h'
    · exact absurd h (hnoO a ⟨_, List.mem_singleton_self _, h'⟩)
    · exact holdN (hold h')
  have hla := hpost.apart
  have hof : ∀ b ∈ (h'.ptr, size * h'.cap.toNat) :: (pre ++ bs), b ∈ σ2.live := fun b hb => by
    rw [hlive']; exact List.mem_append_left _ hb
  have hmem' := hla.2.2 _ (hof _ List.mem_cons_self)
  have hH : ∀ j < size * h'.cap.toNat, σ0.own (h'.ptr + BitVec.ofNat 64 j) ∨ Unm m0 (h'.ptr + BitVec.ofNat 64 j) := by
    rcases hmv with he | hH
    · have he := (Prod.mk.inj (List.singleton_inj.mp he)).2
      have := Nat.mul_lt_mul_of_pos_left hcap2 hz
      omega
    · intro j hj
      rcases ((hH _ (List.mem_singleton_self _)).2.2 j hj).1 with h | h | h
      · exact hrt1.own _ h
      · exact hk0.isNoneRt h
      · exact holdN (hold h)
  have hblks2 : Blks rt σ0 m0 ((h'.ptr, size * h'.cap.toNat) :: (pre ++ bs)) st2.data := by
    refine ⟨σ2, hrt2, hlive', fun b hb => ?_⟩
    have hm2 := hla.2.2 _ (hof b hb)
    have hn2 := hla.1 _ (hof b hb)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hm2.2.2.1, hp8', hm2.1, hm2.2.1, fun j hj => ⟨hH j hj, hn2 j hj⟩⟩
    · exact ⟨hm2.2.2.1, (hnb1 b (hsub b hb)).2.1, hm2.1, hm2.2.1, fun j hj =>
        ⟨hnew (hsub b hb) hj, hn2 j hj⟩⟩
  have hsame2 : SameBlks (pre ++ bs) st.data.dmem st2.data.dmem := fun b hb u hu => by
    have hb' := hsub b hb
    refine (hpost.frame _ fun h => ?_).trans (hsame1 b hb' u hu)
    have hN := (hnb1 b hb').2.2
    rcases h with h | h | (h | h) | h
    · exact (hN.2.2 u hu).2 h
    · exact newBlk_not_stack hC hN hu (callee_out hC hSr hrsp h).2.2
    · obtain ⟨j, hj, he⟩ := InRange.exists h
      rw [addr_add] at he
      exact hfr hb' hu (o := o + j) (by omega) he
    · exact not_apart_of (hold h) (inRange_lt hu) hnwB hN.2.1 (hapb b hb)
    · have := hN.1 u hu
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have heff : CallEff (c.envAt k g st.data) (Out 608 [] σ0 S m0) m0 B
      (gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) st2.data) 7 [(0, o, o + 16)]
      (fun a => σ1.own a ∨ scratch st1.data Sr a ∨ InRange p (size * cap) a ∨ (st1.data.dmem.get? a).isNone)
      st1.data st2.data (rtRel σ0.own) :=
    CallEff.of_rt_give hpost hk0 (fun a h => hrt1.own a h) (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim (fun h => .inl (by
        obtain ⟨j, hj, rfl⟩ := InRange.exists h
        rw [addr_add]
        refine ⟨(0, o, o + 16), List.mem_singleton_self _, _, 616, hb0, ?_, ?_⟩ <;>
        · dsimp only
          rw [frame_toNat hC (F := 608) (j := o + j) (by omega), h608]
          omega)) fun h => .inr (hold h))
      (fun a h => (holdN h).imp_left .inl) (fun a h => ⟨hold h, holdN (hold h)⟩)
      (fun r b y hr u hu => hk1 _ (hA.wf.mapped r b y hr u hu)) fun r b y hr u hu h => by
        rcases h with h | h | h
        · exact reg0_not_own hC hstd hrt1 (hlt hr) hr hu h
        · exact scratch_miss hC hSr hstd hrsp (fun r h5 b y hr => absurd (hlt hr) (by omega)) hr hu h
        · obtain ⟨h1, h2⟩ := (reg0_ok hC hstd (hlt hr) hr).2 u hu
          rcases holdN h with h | h
          · exact h2 h
          · unfold Unm at h
            rw [Option.isNone_iff_eq_none.mp h] at h1
            cases h1
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none hp, (fun q hq => ?_),
    (by rw [hbd]; exact fun q hq => by cases hq),
    (fun a h => ?_), hP _ _ rfl hdf2 hsame2 h'.cap.toNat hcap2 ea (fun j hj => ?_) (by rw [eb]; exact hblks2)⟩
  · rw [hal] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact alias_arg hB ((fix7 hA hc).kept gk)
  · rw [List.append_assoc] at h
    exact (edge_cov hA hc hB hd (gk 17 (by decide)) ht h).imp_right (Or.imp_right .inl)
  · rw [eb, ← hsame1 _ hmem j hj]
    have h1 := hby j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hj)
    have h2 := (hnb1 _ hmem).2.2.1 j hj
    rw [h1]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
    dsimp only at hx
    rw [hx]
    rfl

/-- **The growth of the newest block**, from a leaf of a cut that writes no block. -/
theorem grow_held (hC : Ctx 608 S [] σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hSr : Sr + 608 ≤ S) {l : Label} {size : Nat} (hz : 0 < size)
    (hres : ReserveStopFor AllocAbort l size 8 rt Sr)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hdf : st.data.df = false) {p : BitVec 64} {cap : Nat} (hcap : 0 < cap)
    (hb : Blks rt σ0 m0 ((p, size * cap) :: bs) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call l i)) {B : Cut2} (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {o : Nat} (h8 : 8 ≤ o) (ho : o + 16 ≤ 608)
    (hdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o)
    (hsi : reg st1.data .rsi = BitVec.ofNat 64 cap) (hdx : 1 ≤ (reg st1.data .rdx).toNat)
    (hfew : cap + (reg st1.data .rdx).toNat < 2 ^ 52)
    (hcx : reg st1.data .rcx = BitVec.ofNat 64 8) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 size)
    (hwc : UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) cap)
    (hwp : UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (o + 8)) p.toNat)
    {σs : List (Nat × Sym)} {a b : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [(0, o, a), (0, o + 8, b)] c B 7 Sy lim [(0, o, o + 16)] [] = true) (hp : B.rs.length ≤ 7)
    (hl : WriteOk M [1] c lim = true) (ht : LimB c (lim ++ [(0, o, o + 16)]) = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hal : B.aliases = [(.ptr 0 616, 6, 0)])
    (hgk : ∀ E d, ∀ j ∈ keep7, gC σs [] [(0, o, a), (0, o + 8, b)] E d j = E.vars j)
    (hga : ∀ E d, gC σs [] [(0, o, a), (0, o + 8, b)] E d a = word d.dmem (E.base 0 + BitVec.ofNat 64 o))
    (hgb : ∀ E d, gC σs [] [(0, o, a), (0, o + 8, b)] E d b = word d.dmem (E.base 0 + BitVec.ofNat 64 (o + 8)))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ (d2 : MachineData) (g' : Nat → BitVec 64),
      g' = gC σs [] [(0, o, a), (0, o + 8, b)] (c.envAt k g st.data) d2 → d2.df = false →
      SameBlks bs st.data.dmem d2.dmem → ∀ cap', cap < cap' → g' a = BitVec.ofNat 64 cap' →
      (∀ j < size * cap, d2.dmem.get? (g' b + BitVec.ofNat 64 j) = st.data.dmem.get? (p + BitVec.ofNat 64 j)) →
      Blks rt σ0 m0 ((g' b, size * cap') :: bs) d2 → P' g' d2) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' g' st2
      (rtRel σ0.own)) ∨ AllocAbort st2) st1 :=
  grow_mid hC h16 hSr hz hres hA hc hstd hno hdf hcap (pre := []) hb hm hpc hi hsp h8 ho hdi hsi hdx hfew hcx hr8 hwc hwp hok hp
    hl ht hB hd hbd hal hgk hga hgb hP

end

end

end ProverAsm.Commit.X64.Rows
