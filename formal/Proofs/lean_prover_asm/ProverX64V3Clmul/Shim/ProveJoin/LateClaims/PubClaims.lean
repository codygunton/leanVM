import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubPoint
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubValues
import ProverAsm.Heavy

/-!
# The public input's three claims

`pub_claims`: 5976 to 6204, with one other end, a refused allocation: the three claims are in 21 words at 1344 of the frame (`threeWords`), each with a copy of the point in a new held block; the point itself is freed.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt reduceNibbles)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear)
open ProverAsm.Bus.X64.ProductsInto (limbW)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

/-- The value of a claim on a limb of the public input, whose two words have the limbs `p` and `q`. -/
def pubVal (r : E) (p q : K) : E := ofK p + r * (ofK q + ofK p)

/-- **The seven words of a claim** on column `c`, its point at `q`. -/
def sevenWords (n : Nat) (q : BitVec 64) (c : Nat) (v : E) : List (BitVec 64) := [BitVec.ofNat 64 n, q, BitVec.ofNat 64 n, BitVec.ofNat 64 c, limbW v 0, limbW v 1, limbW v 2]

/-- **The words of the three claims.** -/
def threeWords (n : Nat) (q0 q1 q2 : BitVec 64) (va vb : E) : List (BitVec 64) := sevenWords n q0 0 va ++ (sevenWords n q1 1 vb ++ sevenWords n q2 2 0)

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ws : List (BitVec 64 × Nat)} {k n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {To Ti pl q : BitVec 64} {r : E} {p0 p1 x0 x1 : K}

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

/-- **The table of the reductions' spill**, as a region of a template. -/
theorem nib_in {m : MachineData} (N : NibUse S σ T pool wp tb cell sc blocks m0) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own m) :
    Seen S m0 m.dmem (addrOf nibL, 16) ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf nibL + BitVec.ofNat 64 0) 8 nib0 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf nibL + BitVec.ofNat 64 8) 8 nib1 := by
  have hro : (addrOf nibL, 16) ∈ [(addrOf nibL, 16)] := List.mem_singleton.mpr rfl
  have now := fun q (hq : InRange (addrOf nibL) 16 q) ↦ N.ro.now H K (q := q) ⟨_, hro, hq⟩
  have word : ∀ {o v : Nat}, v < 256 ^ 8 → o + 8 ≤ 16 → (∀ i < 8, reduceNibbles[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) → ProverAsm.Runtime.WordAt m.dmem (addrOf nibL + BitVec.ofNat 64 o) 8 v := fun {o v} hv ho hw ↦ wordAt_of_digits hv fun i hi ↦ by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp (hw i hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (now _ (inRange_lt' (by omega))).1, N.bytes _ hl, e]
  exact ⟨⟨show 0 < 16 by decide, (N.ro.off _ hro).1, fun i hi ↦ (now _ (inRange_lt' hi)).2.1, fun q hq ↦ (now q hq).2.2.2.2.2⟩, word (o := 0) (v := nib0) (by decide) (by decide) (by decide), word (o := 8) (v := nib1) (by decide) (by decide) (by decide)⟩

omit H in
theorem tmb_frame {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)} {ro : List Nat} {labels : List (Kraken.Label × Nat)} {vregs : List (RegMm × List Sym)} {bs : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)} {vs : List (BitVec 64)} {m : MachineData} :
    ((tmb i ret regs words rs ro labels vregs bs aliases).envAt k (ghosts m0 vs) m).regions[0]? = some (BusTables.frameReg m0) := rfl

omit H in
theorem nib_bound (N : NibUse S σ T pool wp tb cell sc blocks m0) {E : Env} (h : E.base 1 = addrOf nibL) : ((alignFact 1 16).1.eval E).toNat < (alignFact 1 16).2 := by
  show ((E.base 1 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
  rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact mask_lt N.aligned

variable (hpl : Placed peCode k)
include hpl

/-- **The three claims on the public input.** -/
theorem pub_claims (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (N : NibUse S σ T pool wp tb cell sc blocks m0) (hng : GotApart (addrOf nibL) 16) (hset : MemsetSpec rt Sr) (h0 : 0 < n) (hn : n < 2 ^ 32)
    (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 5976 ws ws σ' st) {zp : Nat} (hz : 24 * ncol ≤ zp) (hpm : (pl, zp) ∈ ws)
    (w1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 1984) 8 ncol) (w2 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 1976) 8 pl.toNat) (w3 : ProverAsm.Runtime.WordAt st.data.dmem pl 8 1) (w4 : ProverAsm.Runtime.WordAt st.data.dmem (pl + BitVec.ofNat 64 8) 8 n) (hr : BytesAt st.data.dmem (fr m0 928) r.toBytes)
    (i0 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 912) 8 (limbW (ofK p0) 0).toNat) (i1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 1336) 8 (limbW (ofK p1) 0).toNat) (i3 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 128) 8 (limbW (ofK x0) 0).toNat)
    (i4 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 904) 8 (limbW (ofK x1) 0).toNat) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' q0 q1 q2, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 6204 ((q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) ws σ'' st' → reg st'.data .r14 = pl → reg st'.data .r15 = BitVec.ofNat 64 ncol →
      FrWords m0 st'.data.dmem 1344 (threeWords n q0 q1 q2 (pubVal r p0 x0) (pubVal r p1 x1)) → (∀ q ∈ [q0, q1, q2], EsAt st'.data.dmem q (pubPt r n) ∧ q ≠ 0 ∧ q.toNat % 8 = 0) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have tn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (pubPt r n).length = n := pubPt_length h0
  refine pub_point H hpl U hset h0 hn h hz hpm w1 w2 w3 w4 hr stop fun s1 σ1 q c1 c2 K1 f1 o1 e1 g1 g2 g3 g4 ep1 w112 ↦ ?_
  have hqm : (q, 24 * n) ∈ (q, 24 * n) :: ws := List.mem_cons_self
  refine clone_step H hpl U (j := 0) (by decide) hl h0 hn K1 c1 c2 e1 g1 g2 g3 g4 hqm ep1 stop fun s2 σ2 q0 pc2 K2 f2 o2 e2 a1 a2 a3 a4 a5 ↦ ?_
  have f12 : FrSame m0 [(112, 120)] st.data.dmem s2.data.dmem := frSame_add f1 f2 rfl
  have rw2 := limb_words (fun i hi ↦ (f12.byte (o := 928) (n := 24) rfl (by decide) (by rwa [NativeProver.Transcript.length_toBytes] at hi)).trans (hr i hi) : BytesAt s2.data.dmem (fr m0 928) r.toBytes)
  have r0 := rw2 0
  have r1 := rw2 1
  have r2 := rw2 2
  rw [← fr_add] at r0 r1 r2
  have FB : ∀ {E : Env}, E.regions[0]? = some (BusTables.frameReg m0) → ∀ {o : Nat}, o % 16 = 0 → o < 2888 → ((alignFactAt 0 (o + 8) 16).1.eval E).toNat < (alignFactAt 0 (o + 8) 16).2 := fun {E} hE {o} h1 h2 ↦ frame_bound H hE rfl h1 h2
  -- the first claim
  obtain ⟨n1, n2, n3⟩ := nib_in H N K2
  refine go_bounds H hpl K2 okClA [q0, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, 0, 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, limbW (ofK p0) 0, limbW (ofK x0) 0] 0 rfl ⟨nib_bound N rfl, FB tmb_frame (by decide) (by decide), FB tmb_frame (by decide) (by decide), FB tmb_frame (by decide) (by decide), trivial⟩
    pc2 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact n1) (List.pairwise_singleton _ _) (.inl rfl) e2 ⟨a1.rbp, a1.r12, a1.r14, a1.r15, a3, a2, trivial⟩ ⟨r0, r1, r2, f12.word rfl (by decide) i0, f12.word rfl (by decide) i3, n2, n3, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := G3.regs
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, -⟩ := G3.words
  obtain ⟨va0, va1, va2⟩ := pa_vals (cClA.envAt k (ghosts m0 [q0, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, 0, 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, limbW (ofK p0) 0, limbW (ofK x0) 0]) s2.data) r p0 x0 rfl rfl rfl rfl rfl
  rw [va0] at u4
  rw [va1] at u5
  rw [va2] at u6
  have o3 := Got.held H K2 G3 rfl
  have f23 : FrSame m0 [(144, 160), (192, 208), (480, 536)] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have f13 : FrSame m0 pubL st.data.dmem s3.data.dmem := frSame_add (f12.mono rfl) f23 rfl
  have q0m : (q0, 24 * n) ∈ (q0, 24 * n) :: (q, 24 * n) :: ws := List.mem_cons_self
  have ES : ∀ {x : BitVec 64} {own : List (BitVec 64 × Nat)} {d d' : DataMem}, EsAt d x (pubPt r n) → OwnSame own d d' → (x, 24 * n) ∈ own → EsAt d' x (pubPt r n) := fun he ho hm ↦ esAt_same ho hm (by rw [hl]) he
  have pq3 := ES (ES ep1 o2 hqm) o3 (List.mem_cons_of_mem _ hqm)
  -- the second copy and claim
  refine clone_step H hpl U (j := 1) (by decide) hl h0 hn K3 G3.pc.1 G3.pc.2 G3.reach ⟨b1, b2, b3, b4⟩ b5 b6 b7 (List.mem_cons_of_mem _ hqm) pq3 stop fun s4 σ4 q1 pc4 K4 f4 o4 e4 a1 a2 a3 a4' a5' ↦ ?_
  have f14 : FrSame m0 pubL st.data.dmem s4.data.dmem := frSame_add f13 f4 rfl
  obtain ⟨n1, n2, n3⟩ := nib_in H N K4
  refine go_bounds H hpl K4 okClB [q1, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, 0, 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, limbW (ofK p1) 0, limbW (ofK x1) 0] 0 rfl ⟨nib_bound N rfl, FB tmb_frame (by decide) (by decide), FB tmb_frame (by decide) (by decide), trivial⟩
    pc4 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact n1) (List.pairwise_singleton _ _) (.inl rfl) e4 ⟨a1.rbp, a1.r12, a1.r14, a1.r15, a3, a2, trivial⟩
    ⟨f4.word rfl (by decide) u7, f4.word rfl (by decide) u8, f4.word rfl (by decide) u9, f4.word rfl (by decide) u10, f14.word rfl (by decide) i1, f14.word rfl (by decide) i4, n2, n3, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s5 G5 K5 ↦ ?_, trivial⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := G5.regs
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, -⟩ := G5.words
  obtain ⟨vb0, vb1, vb2⟩ := pb_vals (cClB.envAt k (ghosts m0 [q1, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, 0, 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, limbW (ofK p1) 0, limbW (ofK x1) 0]) s4.data) r p1 x1 rfl rfl rfl rfl rfl
  rw [vb0] at v4
  rw [vb1] at v5
  rw [vb2] at v6
  have o5 := Got.held H K4 G5 rfl
  have f45 : FrSame m0 [(536, 592)] s4.data.dmem s5.data.dmem := FrSame.mono G5.frame rfl
  have f35 : FrSame m0 [(536, 592)] s3.data.dmem s5.data.dmem := frSame_add (f4.mono rfl) f45 rfl
  have mq5 : (q, 24 * n) ∈ (q1, 24 * n) :: (q0, 24 * n) :: (q, 24 * n) :: ws := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqm)
  have pq5 := ES (ES pq3 o4 (List.mem_cons_of_mem _ hqm)) o5 mq5
  have p05 := ES (ES (ES a4 o3 q0m) o4 q0m) o5 (List.mem_cons_of_mem _ q0m)
  have p15 := ES a4' o5 List.mem_cons_self
  -- the third copy and claim
  refine clone_step H hpl U (j := 2) (by decide) hl h0 hn K5 G5.pc.1 G5.pc.2 G5.reach ⟨b1, b2, b3, b4⟩ b5 b6 b7 mq5 pq5 stop fun s6 σ6 q2 pc6 K6 f6 o6 e6 a1 a2 a3 a4'' a5'' ↦ ?_
  have f36 : FrSame m0 [(536, 592)] s3.data.dmem s6.data.dmem := frSame_add f35 f6 rfl
  have f56 := f6
  have f26 : FrSame m0 [(144, 160), (192, 208), (480, 592)] s2.data.dmem s6.data.dmem := frSame_add (f23.mono rfl) f36 rfl
  have f16 : FrSame m0 pubL st.data.dmem s6.data.dmem := frSame_add f13 f36 rfl
  have k6 : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ6 lines' ((q, 24 * n) :: (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) s6.data := K6.perm (List.perm_middle (l₁ := [(q2, 24 * n), (q1, 24 * n), (q0, 24 * n)])).symm
  obtain ⟨n1, n2, n3⟩ := nib_in H N k6
  have gs := got_seen H k6 (l := "free") free_sym
  have gap : Apart (addrOf nibL) 16 (gotAddr "free") 8 := Fragment.apart_of_disjoint (by decide) (by decide) n1.noWrap gs.noWrap fun x hx hy ↦ by
    have := hng "free" free_sym (x - gotAddr "free").toNat hy
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact this hx
  have o16 : OwnSame ws st.data.dmem s6.data.dmem := ((((o1.trans (o2.sub fun _ h ↦ List.mem_cons_of_mem _ h)).trans (o3.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).trans (o4.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).trans
    (o5.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).trans (o6.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have h6 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL s6.data.dmem 6147 ((q, 24 * n) :: (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) ((q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) σ6 s6 := ⟨pc6, k6, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, e6⟩
  refine go_bounds H hpl k6 okClC [q2, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, gotAddr "free", 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 n, q0, BitVec.ofNat 64 n, BitVec.ofNat 64 0, limbW (pubVal r p0 x0) 0, limbW (pubVal r p0 x0) 1, limbW (pubVal r p0 x0) 2,
      BitVec.ofNat 64 n, q1, BitVec.ofNat 64 n, BitVec.ofNat 64 1, limbW (pubVal r p1 x1) 0, limbW (pubVal r p1 x1) 1, limbW (pubVal r p1 x1) 2] 0 rfl ⟨nib_bound N rfl, FB tmb_frame (by decide) (by decide), FB tmb_frame (by decide) (by decide), trivial⟩
    pc6 (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact gap, List.pairwise_singleton _ _⟩) (.inl rfl) e6 ⟨a1.rbp, a1.r12, a1.r14, a1.r15, a3, a2, trivial⟩ ?_ rfl ⟨rfl, rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun s7 G7 K7 ↦ ?_, fun s7 G7 K7 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact n1
    · rw [List.mem_singleton.mp hr]; exact gs
  · exact ⟨f36.word rfl (by decide) u7, f36.word rfl (by decide) u8, f36.word rfl (by decide) u9, f36.word rfl (by decide) u10, f36.word rfl (by decide) u0, f36.word rfl (by decide) u1, f36.word rfl (by decide) u2, f36.word rfl (by decide) u3, f36.word rfl (by decide) u4, f36.word rfl (by decide) u5, f36.word rfl (by decide) u6,
      f56.word rfl (by decide) v0, f56.word rfl (by decide) v1, f56.word rfl (by decide) v2, f56.word rfl (by decide) v3, f56.word rfl (by decide) v4, f56.word rfl (by decide) v5, f56.word rfl (by decide) v6, f26.word rfl (by decide) (by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 n).toNat; rw [tn]; exact f2.word rfl (by decide) w112),
      n2, n3, LateClaims.got_word k6 free_sym, trivial⟩
  · have := (isE_nat (x := n) (y := 0) G7.conds.1 rfl rfl (by omega) (by decide)).mp rfl
    omega
  obtain ⟨y1, y2, y3, -⟩ := G7.regs
  obtain ⟨vc0, vc1, vc2⟩ := pc_vals (cClC.envAt k (ghosts m0 [q2, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, addrOf nibL, gotAddr "free", 0, 0, 0, 0, 0, limbW r 0, limbW r 1, limbW r 2, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 n, q0, BitVec.ofNat 64 n, BitVec.ofNat 64 0, limbW (pubVal r p0 x0) 0, limbW (pubVal r p0 x0) 1,
    limbW (pubVal r p0 x0) 2, BitVec.ofNat 64 n, q1, BitVec.ofNat 64 n, BitVec.ofNat 64 1, limbW (pubVal r p1 x1) 0, limbW (pubVal r p1 x1) 1, limbW (pubVal r p1 x1) 2]) s6.data) r rfl rfl rfl
  have W7 : FrWords m0 s7.data.dmem 1344 (threeWords n q0 q1 q2 (pubVal r p0 x0) (pubVal r p1 x1)) := by
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, -⟩ := G7.words
    rw [vc0] at t18
    rw [vc1] at t19
    rw [vc2] at t20
    intro i hi
    have hi : i < 21 := hi
    interval_cases i
    exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20]
  refine Here.free H U.free U.deep h6 (kp := (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) (kp' := (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws) (fun c hc ↦ List.mem_cons_of_mem _ hc) (fun c hc ↦ ⟨hc, hc⟩) G7 K7 rfl rfl y3 fun s8 σ8 h8 rr ww ↦ ?_
  have f18 : FrSame m0 pubL st.data.dmem s8.data.dmem := frSame_add f16 h8.frame rfl
  refine cont s8 σ8 q0 q1 q2 ⟨h8.pc, h8.kept, frSame_add h.frame f18 rfl, (h.same.trans o16).trans (h8.same.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))), h8.reach⟩ ((rr .r14 rfl).trans y1) ((rr .r15 rfl).trans y2) (fun i hi ↦ ww _ _ (by have : i < 21 := hi; omega) (W7 i hi)) ?_
  have m2 : (q2, 24 * n) ∈ (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws := List.mem_cons_self
  have m1 : (q1, 24 * n) ∈ (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws := List.mem_cons_of_mem _ List.mem_cons_self
  have m0' : (q0, 24 * n) ∈ (q2, 24 * n) :: (q1, 24 * n) :: (q0, 24 * n) :: ws := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have n0 : (q0, 24 * n) ∈ (q1, 24 * n) :: (q0, 24 * n) :: (q, 24 * n) :: ws := List.mem_cons_of_mem _ q0m
  have n1' : (q1, 24 * n) ∈ (q1, 24 * n) :: (q0, 24 * n) :: (q, 24 * n) :: ws := List.mem_cons_self
  refine List.forall_mem_cons.mpr ⟨⟨ES (ES p05 o6 n0) h8.same m0', a5⟩, List.forall_mem_cons.mpr ⟨⟨ES (ES p15 o6 n1') h8.same m1, a5'⟩, List.forall_mem_cons.mpr ⟨⟨ES a4'' h8.same m2, a5''⟩, fun _ h ↦ absurd h List.not_mem_nil⟩⟩⟩

end

#guard_axioms pub_claims

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
