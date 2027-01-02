module

public import ProverAsm.Whir.Rec.OpenFirst.PathToks
public import ProverX64V3Clmul.Whir.JoinBytes.Contract
public import ProverAsm.Whir.Rec.OpenLater.Pre
import all ProverAsm.Whir.Rec.OpenFirst.PathJoinWalks
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverAsm.Whir.Open.Calls.Swap
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: the tokens are joined (x86-64)

`path_join`: from directive 4284 to 4299, where the `Vec<u8>` at 960 has the tokens' bytes, the last token first, and the tokens' blocks and the list's are gone. Or an allocation was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes VecBytesAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Whir.Open (slot_lent block_lent own_live)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Whir.Rec.OpenLater (own_apart rsp_ret)
open ProverX64V3Clmul.Whir.JoinBytes (JoinPre JoinPost JoinSpec)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the loop over the levels and the join write. -/
def joinL : List (Nat × Nat) := (960, 984) :: (3136, 3232) :: pathL

/-- **The tokens are joined**: the bytes `xs` are in the block `jp` of `jc` bytes, and the list and the tokens are gone. -/
structure JoinedAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (own1 : List (BitVec 64 × Nat)) (P : PathN) (mS : MachineData) (σ' : RtState) (jp : BitVec 64) (jc : Nat) (xs : List UInt8) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines ((jp, jc) :: (P.sp, P.cS) :: own1) m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) joinL mS.dmem m.dmem
  same : OwnSame ((ps, proverStateBytes) :: own1) mS.dmem m.dmem
  bytes : VecBytesAt m.dmem (fr m0 960) jp jc xs
  rbp : reg m .rbp = P.sp
  r15 : reg m .r15 = P.pv
  rbx : reg m .rbx = P.tag
  r14 : reg m .r14 = reg mS .r14

/-- The list of the tokens as the join takes it. -/
def joinArgs (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) : ProverX64V3Clmul.Whir.JoinBytes.Args :=
  ⟨⟨BitVec.ofNat 64 tc, tp⟩, ts.map fun t ↦ (⟨BitVec.ofNat 64 t.2.length, t.1⟩, t.2)⟩

end

public section

theorem join_blocks {tp : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} (h0 : 0 < tc) (h1 : tc < 2 ^ 64) (hb : ∀ t ∈ ts, 0 < t.2.length ∧ t.2.length < 2 ^ 32) :
    (joinArgs tp tc ts).blocks = (tp, 24 * tc) :: ts.map fun t ↦ (t.1, t.2.length) := by
  have nz : ∀ {n : Nat}, 0 < n → n < 2 ^ 64 → BitVec.ofNat 64 n ≠ 0 := fun h h' e ↦ by
    have := congrArg BitVec.toNat e
    rw [toNat_of h'] at this
    have h2 : (0 : BitVec 64).toNat = 0 := rfl
    omega
  unfold ProverX64V3Clmul.Whir.JoinBytes.Args.blocks joinArgs VecHdr.block
  simp only
  rw [ite_eq_right (nz h0 h1), toNat_of h1, List.singleton_append]
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := hb t List.mem_cons_self
    rw [List.map_cons, List.flatMap_cons, List.map_cons, ih fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)]
    simp only
    rw [ite_eq_right (nz ht.1 (by omega)), toNat_of (by omega), Nat.one_mul, List.singleton_append]

theorem join_bytes (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) : (joinArgs tp tc ts).bytes = (ts.map (·.2)).reverse.flatten := by
  unfold ProverX64V3Clmul.Whir.JoinBytes.Args.bytes joinArgs
  rw [← List.map_reverse, ← List.map_reverse, List.flatMap_map, List.flatMap_def]

theorem flat_few {n : Nat} : ∀ {l : List (List UInt8)}, (∀ x ∈ l, x.length ≤ n) → l.flatten.length ≤ n * l.length
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := flat_few fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp : BitVec 64} {tc kj : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat}
  {k : Nat} {s0 st : MachineState} {Z : MachineState → Prop}

/-- **The tokens are joined.** -/
theorem path_join (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hSr0 : Sr + (recFrame + 16) ≤ S) (hj : JoinSpec kj rt Sr)
    (h : PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS recFrame [] σ' tp tc ts ks st.data) (h0 : 0 < ts.length) (ht : ts.length ≤ 2 ^ 20) (hb : ∀ t ∈ ts, 0 < t.2.length ∧ t.2.length ≤ 2 ^ 20)
    (hpc : st.pc = Host.addrOf (k + 4284)) (hbp : reg st.data .rbp = P.sp) (h15 : reg st.data .r15 = P.pv) (hbx : reg st.data .rbx = P.tag) (hsi0 : reg st.data .rsi = fr m0 3136) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : ∀ st' σ2 jp jc, st'.pc = Host.addrOf (k + 4299) → JoinedAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS σ2 jp jc (ts.map (·.2)).reverse.flatten st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Z st') :
    Eventually (step1 Host.exe) Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hle := h.le
  obtain ⟨m1, m2, m3, hnd⟩ := h.mem
  have v1 := own_live h.kept m1
  have htc : tc < 2 ^ 63 := by have := v1.2.2.2.1; simp only at this; omega
  let rs : List (BitVec 64) := [P.sp, P.pv, P.tag]
  have hA : Mid8At m0 [] p4284 (mg m0 st.data [] rs []) := rfl
  let E := p4284.envAt k (mg m0 st.data [] rs []) st.data
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have f1168 := gv h.cap
  have f1176 : (NativeRustcX64.Sym.var (1000 + 1176)).eval E = tp := (gv h.ptr).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have f1184 := gv h.len
  have e3160 : (NativeRustcX64.Sym.bin .add .W64 (.var (1000 + 1176)) (.bin .mul .W64 (.bin .add .W64 (.var (1000 + 1184)) (.bin .mul .W64 (.var (1000 + 1184)) (.lit 2))) (.lit 8))).eval E = tp + BitVec.ofNat 64 (24 * ts.length) :=
    pv_add (i := 0) (f1176.trans (p0 tp)) (nv_mul (nv_add f1184 (nv_mul f1184 2)) 8) (by omega)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h.kept) hS hp q4284 hA extra_nil .nil hpc (us := [1168, 1176, 1184]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp, h15, hbx, trivial⟩
    trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  obtain ⟨own, hown⟩ : ∃ o, o = [] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) := ⟨_, rfl⟩
  have hk0 := h.kept
  rw [← hown] at hk0 m1 m2 m3 hnd
  obtain ⟨hM, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 3144, 3184), (0, 3208, 3216)]) (L := [(0, 8), (3136, 3208)]) (R := (ps, proverStateBytes) :: own) H hAr (Mid.start hk0) hS hA extra_nil .nil
    (fun b hb ↦ List.mem_cons.mp hb) hl rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩ rfl
  have hk := hM.kept
  have hdi : reg st1.data .rdi = fr m0 960 := (leaf_reg hl (v := .ptr 0 968) rfl).trans (ptr8 hA 960)
  have hsi : reg st1.data .rsi = fr m0 3136 := (leaf_reg hl (v := .reg .rsi) rfl).trans hsi0
  have w0 : FrWord m0 3136 tp.toNat st1.data := by
    have := fr8 hA hl (o := 3136) (v := .var (1000 + 1176)) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from f1176] at this
  have w8 : FrWord m0 3144 tp.toNat st1.data := by
    have := fr8 hA hl (o := 3144) (v := .var (1000 + 1176)) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from f1176] at this
  have w16 : FrWord m0 3152 tc st1.data := by
    have := fr8 hA hl (o := 3152) (v := .var (1000 + 1168)) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from f1168, toNat_of (by omega)] at this
  have w24 : FrWord m0 3160 (tp + BitVec.ofNat 64 (24 * ts.length)).toNat st1.data := by
    have := fr8 hA hl (o := 3160) (v := .bin .add .W64 (.var (1000 + 1176)) (.bin .mul .W64 (.bin .add .W64 (.var (1000 + 1184)) (.bin .mul .W64 (.var (1000 + 1184)) (.lit 2))) (.lit 8))) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from e3160] at this
  have w32 : FrWord m0 3168 0 st1.data := fr8 hA hl (o := 3168) (v := .lit 0) rfl
  have w64 : FrWord m0 3200 0 st1.data := fr8 hA hl (o := 3200) (v := .lit 0) rfl
  have mt : ∀ x ∈ tokBs ts, x ∈ own := fun x hx ↦ by rw [hown]; simp [hx]
  have toks1 : TokL st1.data.dmem tp ts := h.toks.keep (fun i hi ↦ hM.same _ (List.mem_cons_of_mem _ m1) _ (inRange_lt' (by show i < 24 * tc; omega))) fun x hx q hq ↦ hM.same x (List.mem_cons_of_mem _ (mt x hx)) q hq
  -- The blocks that the call takes.
  obtain ⟨old, hold⟩ : ∃ o, o = (joinArgs tp tc ts).blocks := ⟨_, rfl⟩
  have hold' := hold.trans (join_blocks (tp := tp) (tc := tc) (ts := ts) (by omega) (by omega) fun t ht ↦ ⟨(hb t ht).1, by have := (hb t ht).2; omega⟩)
  have mold : ∀ x, x ∈ old ↔ x = (tp, 24 * tc) ∨ x ∈ tokBs ts := fun x ↦ by rw [hold', List.mem_cons]; simp [tokBs]
  have osub : ∀ b ∈ old, b ∈ own := fun b hb ↦ ((mold b).mp hb).elim (fun e ↦ e ▸ m1) (mt b)
  have ond : old.Nodup := by
    rw [hown, List.nil_append] at hnd
    have h1 : tokBs ts = (ts.map fun t ↦ (t.1, t.2.length)).reverse := rfl
    rw [hold']
    rw [h1] at hnd
    simp only [List.nodup_append, List.nodup_reverse, List.nodup_cons, List.mem_reverse, List.mem_cons] at hnd ⊢
    exact ⟨fun hx ↦ hnd.2.2 _ hx _ (.inl rfl) rfl, hnd.1⟩
  obtain ⟨a1, a2⟩ := slot_lent H hk (by omega) hSr (o := 960) (k := 24) (by decide)
  obtain ⟨b1, b2⟩ := slot_lent H hk (by omega) hSr (o := 3136) (k := 96) (by decide)
  have hL : Lent S Sr ps own m0 st1.data ((fr m0 960, 24) :: (fr m0 3136, 96) :: old) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact a1 _ (List.mem_singleton_self _)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact b1 _ (List.mem_singleton_self _)
    · exact block_lent H hk (by omega) hSr (osub r hr) (o := 0) (k := r.2) (by omega) r (by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact List.mem_singleton_self _)
  have far : ∀ {o n : Nat}, 0 < n → (∀ q, InRange (fr m0 o) n q → scratchRet m0 S q) → NoWrap (fr m0 o) n → ∀ r ∈ old, Apart (fr m0 o) n r.1 r.2 := fun h0 hs hw r hr ↦
    Fragment.apart_of_disjoint h0 (own_live hk (osub r hr)).2.2.2.2.1 hw (own_live hk (osub r hr)).2.1 fun q hq hq' ↦ hk.own_stk H (osub r hr) hq' (hs q hq)
  have sl : ∀ {o : Nat}, o < recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun ho ↦ H.slot_nat hAr.wrap (by omega) (by omega)
  have hpw : ((fr m0 960, 24) :: (fr m0 3136, 96) :: old).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨far (n := 96) (by decide) b2 (b1 _ (List.mem_singleton_self _)).1, ond.imp_of_mem fun hx hy hne ↦ own_apart hk.own (osub _ hx) (osub _ hy) hne⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · refine Fragment.apart_of_disjoint (Nat.succ_pos 23) (Nat.succ_pos 95) (a1 _ (List.mem_singleton_self _)).1 (b1 _ (List.mem_singleton_self _)).1 fun q hq hq' ↦ ?_
      have e1 := (inRange_iff (a1 _ (List.mem_singleton_self _)).1).mp hq
      have e2 := (inRange_iff (b1 _ (List.mem_singleton_self _)).1).mp hq'
      rw [show (slot m0 recFrame 960).toNat = _ from sl (by omega)] at e1
      rw [show (slot m0 recFrame 3136).toNat = _ from sl (by omega)] at e2
      omega
    · exact far (n := 24) (by decide) a2 (a1 _ (List.mem_singleton_self _)).1 r hr
  have hreg := hL.regions H hk (by omega) (by omega) hSr (fun r hr h0 ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd h0 (by simp)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd h0 (by simp)
    · exact absurd h0 (by have := (own_live hk (osub r hr)).2.2.2.2.1; omega)) hpw
  have at' : ∀ {o v : Nat} (i : Nat), FrWord m0 (o + i) v st1.data → WordAt st1.data.dmem (off (fr m0 o) i) 8 v := fun {o v} i hw ↦ by
    rw [off, show fr m0 o + BitVec.ofNat 64 i = fr m0 (o + i) from (fr_off o i).symm]
    exact hw
  have hby := join_bytes tp tc ts
  have hlen : (joinArgs tp tc ts).toks.length = ts.length := by simp [joinArgs]
  have map : ∀ o n, o + n + 8 ≤ 7832 → Mapped st1.data.dmem (fr m0 o) n := fun o n hn i hi ↦ by
    have := slot_map H hAr hk hS (i := o + 8 + i) (by omega)
    rwa [show BitVec.ofNat 64 (o + 8 + i) = BitVec.ofNat 64 (o + 8) + BitVec.ofNat 64 i from BitVec.ofNat_add _ _, ← BitVec.add_assoc, base_slot] at this
  have hP : JoinPre rt Sr σ' (joinArgs tp tc ts) st1.data := by
    refine {
      rt := hk.rtPre H (by omega) hSr
      rule := hk.rule H (by decide) (by omega)
      result := by rw [hdi]; exact map 960 _ (by decide)
      iter := by rw [hsi]; exact map 3136 _ (by decide)
      buf := by rw [hsi]; exact w0
      next := by rw [hsi]; exact at' (o := 3136) 8 w8
      cap := by rw [hsi, show (joinArgs tp tc ts).buf.cap.toNat = tc from toNat_of (by omega)]; exact at' (o := 3136) 16 w16
      stop := by rw [hsi, hlen]; exact at' (o := 3136) 24 w24
      front := by rw [hsi]; exact at' (o := 3136) 32 w32
      back := by rw [hsi]; exact at' (o := 3136) 64 w64
      bufNZ := v1.2.2.1
      len := by rw [hlen, show (joinArgs tp tc ts).buf.cap.toNat = tc from toNat_of (by omega)]; exact hle
      toks := fun i hi ↦ ?_
      live := fun b hb ↦ hk.own.live _ (osub b (hold ▸ hb))
      some := ⟨fun e ↦ by have := congrArg List.length e; rw [hlen] at this; simp only [List.length_nil] at this; omega, fun t ht ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (hb u hu).1⟩
      few := ?_
      apart := by rw [hdi, hsi, ← hold]; exact hreg }
    · have hi' : i < ts.length := hlen ▸ hi
      have he : (joinArgs tp tc ts).toks[i] = (⟨BitVec.ofNat 64 ts[i].2.length, ts[i].1⟩, ts[i].2) := by simp [joinArgs]
      rw [he]
      obtain ⟨t1, t2, t3, t4⟩ := toks1 i hi'
      have hbi := hb _ (List.getElem_mem hi')
      have hl64 : (BitVec.ofNat 64 ts[i].2.length).toNat = ts[i].2.length := toNat_of (by omega)
      refine ⟨⟨by rw [hl64]; exact t1, ?_, ?_, by rw [hl64]⟩, ?_, by rw [hl64]; omega, t4⟩
      · show WordAt _ (off tp (24 * i) + BitVec.ofNat 64 8) 8 _
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact t2
      · show WordAt _ (off tp (24 * i) + BitVec.ofNat 64 16) 8 _
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact t3
      · exact (own_live hk (mt (ts[i].1, ts[i].2.length) (mem_tokBs.mpr ⟨_, List.getElem_mem hi', rfl⟩))).2.2.1
    · rw [hby]
      have := flat_few (n := 2 ^ 20) (l := (ts.map (·.2)).reverse) fun x hx ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact (hb t ht).2
      rw [List.length_reverse, List.length_map] at this
      omega
  refine call_step (hj.orAbort σ' (joinArgs tp tc ts)) hl.2.2.1 hP hr1 (fun st2 hpc2 hsp2 hQ hr2 ↦ ?_) fun st2 h1 h2 ↦ stop _ (rec_sub callee_join hr1 hl.2.2.1 h1 h2)
  obtain ⟨σ2, jp, jc, hR, hno, hv, hls, hnew, hdf⟩ := hQ
  have hret : retOf st1.data = Host.addrOf (k + 4299) := hl.2.2.2
  rw [hdi, hsi, ← hold] at hR
  rw [hdi, hsi] at hno
  rw [hdi, hby] at hv
  rw [← hold] at hls hnew
  have hbl : 0 < (ts.map (·.2)).reverse.flatten.length := by
    have h1 := hb ts[0] (List.getElem_mem h0)
    have : ts[0].2 ∈ (ts.map (·.2)).reverse := List.mem_reverse.mpr (List.mem_map_of_mem (List.getElem_mem h0))
    exact Nat.lt_of_lt_of_le h1.1 (List.sublist_flatten_of_mem this).length_le
  have hjc : 0 < jc := Nat.lt_of_lt_of_le hbl hv.2.2.2.1
  rw [ite_eq_right (by omega)] at hls hnew
  have hsp' : rspOf st2.data = rspOf m0 - BitVec.ofNat 64 recFrame := rsp_ret hk.rsp hsp2
  -- What the call may write.
  have hV : ∀ q, (InRange (fr m0 960) 24 q ∨ InRange (fr m0 3136) 96 q ∨ InRegions old q) → ∀ b ∈ (P.sp, P.cS) :: own1, ¬ InRange b.1 b.2 q := fun q hq b hb hqb ↦ by
    have hbo : b ∈ own ∧ b ∉ old := by
      rw [hown, List.nil_append] at hnd
      refine ⟨by rw [hown]; simp only [List.nil_append, List.mem_append, List.mem_cons] at hb ⊢; grind, fun ho ↦ ?_⟩
      have := (mold b).mp ho
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd hb
      grind
    rcases hq with hq | hq | ⟨b', hb', hq⟩
    · exact hk.own_stk H hbo.1 hqb (a2 q hq)
    · exact hk.own_stk H hbo.1 hqb (b2 q hq)
    · have hne : b' ≠ b := fun e ↦ hbo.2 (e ▸ hb')
      exact hne (ProverAsm.Whir.Open.own_eq hk (osub _ hb') hbo.1 hq hqb)
  have hko : ∀ b ∈ (P.sp, P.cS) :: own1, b ∈ own ∧ b ∉ old := fun b hb ↦ by
    have hbo : b ∈ own := by rw [hown]; simp only [List.nil_append, List.mem_append, List.mem_cons] at hb ⊢; grind
    exact ⟨hbo, fun ho ↦ hV b.1 (.inr (.inr ⟨b, ho, inRange_self (own_live hk hbo).2.2.2.2.1⟩)) b hb (inRange_self (own_live hk hbo).2.2.2.2.1)⟩
  have hjn : (jp, jc) ∉ (P.sp, P.cS) :: own1 := fun hx ↦ by
    have h1 := hko _ hx
    have h2 := block_lent H hk (by omega) hSr h1.1 (o := 0) (k := jc) (by omega)
    have h3 := ((hnew (jp, jc) (List.mem_singleton_self _)).2.2 0 hjc).1
    have e0 : jp + BitVec.ofNat 64 0 = jp := BitVec.add_zero jp
    rw [show (jp, jc).1 + BitVec.ofNat 64 0 = jp from e0] at h3
    rcases h3 with h3 | h3 | h3
    · exact (h2.now H hk (by omega) ⟨_, List.mem_singleton_self _, by rw [show off (jp, jc).1 0 = jp from e0]; exact inRange_self hjc⟩).1 h3
    · have := (own_live hk h1.1).1 0 hjc
      rw [show (jp, jc).1 + BitVec.ofNat 64 0 = jp from e0] at this
      exact not_none_of_some this h3
    · exact hV jp (.inr (.inr h3)) _ hx (inRange_self hjc)
  have hk2 : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines ((jp, jc) :: (P.sp, P.cS) :: own1) st2.data := by
    refine hk.rtCall (old := old) (new := [(jp, jc)]) H (by omega) hSr hR hsp' hdf hls (fun b hb ↦ .inl (osub b hb)) (fun q hq ↦ ?_) (fun q hq ho ↦ ?_) (fun q hq ↦ hq) (fun b hb ↦ .inr fun q hq ↦ ?_) (fun b hb ↦ ?_) ?_
    · rcases hq with hq | hq | ⟨b, hb, hq⟩
      · exact ((a1 _ (List.mem_singleton_self _)).2 q hq).1
      · exact ((b1 _ (List.mem_singleton_self _)).2 q hq).1
      · exact .inr (.inr ⟨b, osub b hb, hq⟩)
    · rcases hq with hq | hq | hq
      · exact absurd ho (hno q (.inl hq))
      · exact absurd ho (hno q (.inr hq))
      · exact hq
    · have e : q = b.1 + BitVec.ofNat 64 (q - b.1).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact ((hnew b hb).2.2 _ hq).1
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (List.mem_singleton_self _)
      · exact .inl (hko b hb)
    · refine List.nodup_cons.mpr ⟨hjn, ?_⟩
      rw [hown, List.nil_append] at hnd
      exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  have hst : ∀ o < recFrame + 8 + 8, ∀ b ∈ own, ¬ InRange b.1 b.2 (slot m0 recFrame o) := fun o ho b hb hq ↦ by
    have hst := (slot_cases H hAr (F := recFrame) (by omega) ho).1
    exact (hk.own_src hb hq).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  have hf : FrSame m0 recFrame (recFrame + 8 + 8) [(960, 984), (3136, 3232)] st1.data.dmem st2.data.dmem := frSame_rt H hAr hk hSr hR fun o ho hx ↦ by
    have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho
    rcases hx with hx | hx | ⟨b, hb, hq⟩
    · have := (inRange_iff (a1 _ (List.mem_singleton_self _)).1).mp hx
      rw [show (slot m0 recFrame 960).toNat = _ from sl (by omega)] at this
      exact ⟨_, List.mem_cons_self, by simp only; omega⟩
    · have := (inRange_iff (b1 _ (List.mem_singleton_self _)).1).mp hx
      rw [show (slot m0 recFrame 3136).toNat = _ from sl (by omega)] at this
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only; omega⟩
    · exact absurd hq (hst o ho b (osub b hb))
  have hsame : OwnSame ((ps, proverStateBytes) :: own1) st1.data.dmem st2.data.dmem := fun b hb q hq ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ProverAsm.Whir.Open.ps_rt_same H hk hSr hR (fun q hq hx ↦ ?_) q hq
      rcases hx with hx | hx | ⟨b, hb, hx⟩
      · exact H.stk_blocks (a2 q hx) ⟨_, List.mem_cons_self, hq⟩
      · exact H.stk_blocks (b2 q hx) ⟨_, List.mem_cons_self, hq⟩
      · exact hk.own_ps H (osub b hb) hx hq
    · exact hk.own_keep_rt H (by omega) hSr hR (hko b (List.mem_cons_of_mem _ hb)).1 hq fun hx ↦ hV q hx b (List.mem_cons_of_mem _ hb) hq
  have sv := hR.1.1
  exact cont st2 σ2 jp jc (hpc2.trans hret)
    { kept := hk2
      frame := ((h.frame.trans hM.frame).trans hf).mono (by decide)
      same := (h.same.trans (hM.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (m3 b hb))).trans hsame
      bytes := hv
      rbp := (sv .rbp rfl).trans (leaf_reg hl (v := .var 18) rfl)
      r15 := (sv .r15 rfl).trans (leaf_reg hl (v := .var 19) rfl)
      rbx := (sv .rbx rfl).trans (leaf_reg hl (v := .var 20) rfl)
      r14 := ((sv .r14 rfl).trans hM.r14).trans h.r14 } hr2

end

end

#guard_axioms path_join

end ProverAsm.Whir.Rec.OpenFirst
