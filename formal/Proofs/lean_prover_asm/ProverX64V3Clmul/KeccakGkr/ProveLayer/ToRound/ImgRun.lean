module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ImgWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Packs
import ProverAsm.Heavy

/-!
# The images of `RowMaps` in `prove_layer` (x86-64)

- `img_words`: the four words of the product of an embedding and a weight are the model's;
- `WideAt q`: the packs' loop with `q` packs' images made; `FoldAt.wide`, `WideAt.turn`;
- `ImgAt`: the reduced images (`4054`); `FoldAt.images`: from the call of `calloc` (`3957`) to it, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (foldWords basisAt fieldOf)
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Clmul (lo hi carry carry_eq)
open ProverAsm.Model.KeccakGkr.Layer (mulWide)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (toNat_hi toNat_clmul64)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (ConstsOk half eval_prod eval_reduceS)
open ProverX64V3Clmul.KeccakGkr.Layer.MuAt (rmfeLabel)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Runtime (wroteAt_get)
open ProverX64V3Clmul.Trace (wordAt_of_bytesAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- Word `k` of the wide image `n`. -/
def wiW (x : LayerState) (k n : Nat) : Nat := imageWide (foldWords (basisAt x.s) x.rs) (256 * k + n)

/-- Word `k` of the image `n`. -/
def rdW (x : LayerState) (k n : Nat) : Nat := images (fieldOf (basisAt x.s) x.s) (foldWords (basisAt x.s) x.rs) (256 * k + n)

/-- The words in the frame that the code has after the images. -/
structure ImgWords (a : LayerArgs) (m0 m : MachineData) : Prop where
  live : FW m0 m 288 (2 * a.witness.written)
  top : FW m0 m 848 (half a true).1.toNat

/-- **The packs' loop** (`3976`, or `4008` at its end) with the images of `q` packs. -/
structure WideAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w wi : BitVec 64) (i q : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ i st
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 st.data 432 w.toNat
  words : ImgWords a m0 st.data
  fold : ∀ n < 48, FW m0 st.data (1984 + 8 * n) (foldWords (basisAt x.s) x.rs (n / 16) (n % 16))
  rcx : reg st.data .rcx = BitVec.ofNat 64 q
  rax : reg st.data .rax = wi + BitVec.ofNat 64 (6144 + 128 * q)
  rdx : reg st.data .rdx = addrOf rmfeLabel
  r15 : reg st.data .r15 = wi
  r9 : reg st.data .r9 = 2#64
  r14 : reg st.data .r14 = P.packW
  wide : ∀ k < 4, ∀ n < 256, WordAt st.data.dmem (wi + BitVec.ofNat 64 (imO k n)) 8 (if n < 16 * q then wiW x k n else 0)

/-- **The images are reduced** (`4054`): word `k` of image `n` is at `8 (256 k + n)` in the block `rd`. -/
structure ImgAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w wi rd : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ 4054 st
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 st.data 432 w.toNat
  words : ImgWords a m0 st.data
  segs : FW m0 st.data 456 2
  rax : reg st.data .rax = rd
  r15 : reg st.data .r15 = wi
  r14 : reg st.data .r14 = P.packW
  r8 : reg st.data .r8 = lf m0 11456
  imgs : ∀ k < 3, ∀ n < 256, WordAt st.data.dmem (rd + BitVec.ofNat 64 (imO k n)) 8 (rdW x k n)

end

public section

/-! ## The model's words -/

theorem img_words (e : BitVec 64) (f : Nat → BitVec 64) {k : Nat} (hk : k < 4) :
    (carry 3 (fun j ↦ BitVec.clmul e (f j)) k).toNat = addMul 1 3 (fun _ ↦ e.toNat) (fun j ↦ (f j).toNat) (fun _ ↦ 0) k := by
  have hl : ∀ p : BitVec 128, (lo p).toNat = p.toNat % 2 ^ 64 := fun p ↦ by rw [lo, BitVec.toNat_setWidth]
  rw [carry_eq]
  unfold addMul
  simp only [show List.range 1 = [0] from rfl, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil, xorAt, Function.update_apply]
  interval_cases k <;> simp [BitVec.toNat_xor, hl, toNat_hi, toNat_clmul64, Nat.xor_comm]

theorem rmfe_lt (i : Nat) : rmfeEmbed.getD i 0 < 2 ^ 64 := Nat.lt_trans (ProverAsm.Model.KeccakGkr.Layer.rmfeEmbed_lt i) (by decide)

theorem imS_val [Host] {env : Env} {x : LayerState} {q i k : Nat} (hq : q < 16) (hi : i < 16) (hk : k < 4)
    (hf : ∀ n < 48, (fL (1984 + 8 * n)).eval env = BitVec.ofNat 64 (foldWords (basisAt x.s) x.rs (n / 16) (n % 16))) : ((imS q i k).eval env).toNat = wiW x k (16 * q + i) := by
  have hw : ∀ t j, foldWords (basisAt x.s) x.rs t j < 2 ^ 64 := fun _ _ ↦ BitVec.isLt _
  let e : BitVec 64 := BitVec.ofNat 64 (rmfeEmbed.getD i 0)
  let f : Nat → BitVec 64 := fun t ↦ BitVec.ofNat 64 (foldWords (basisAt x.s) x.rs t q)
  have hf' : ∀ t < 3, (fL (1984 + 8 * (16 * t + q))).eval env = f t := fun t ht ↦ by
    rw [hf _ (by omega), show (16 * t + q) / 16 = t by omega, show (16 * t + q) % 16 = q by omega]
  have h1 : (imS q i k).eval env = carry 3 (fun j ↦ BitVec.clmul e (f j)) k := by
    rw [carry_eq, imS, ev_xor]
    congr 1
    · split
      · rw [eval_prod (.inl rfl), hf' k ‹_›]; rfl
      · rfl
    · by_cases h0 : 0 < k
      · rw [ite_eq_left h0, ite_eq_left (show 0 < k ∧ k ≤ 3 by omega), eval_prod (.inr rfl), hf' (k - 1) (by omega)]; rfl
      · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 h.1)]; rfl
  rw [h1, img_words _ _ hk]
  unfold wiW imageWide
  rw [show (256 * k + (16 * q + i)) % 256 % 16 = i by omega, show (256 * k + (16 * q + i)) % 256 / 16 = q by omega, show (256 * k + (16 * q + i)) / 256 = k by omega]
  congr 1
  · funext _
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rmfe_lt i)]
  · funext t
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw t q)]

theorem rdW_eq (x : LayerState) {k n : Nat} (hk : k < 3) (hn : n < 256) : rdW x k n = (fieldOf (basisAt x.s) x.s).reduce4 (fun j ↦ wiW x j n) k := by
  have h := get_setRow (width := 256) hn (fun _ ↦ 0) (fun j ↦ (fieldOf (basisAt x.s) x.s).reduce4 (get (imageWide (foldWords (basisAt x.s) x.rs)) 256 j)) hk
  unfold rdW images PowerField.reduceRowPortable
  rw [show 256 * k + n = k * 256 + n by omega]
  refine h.trans ?_
  congr 1
  funext j
  unfold wiW ProverAsm.Model.KeccakGkr.Power.get
  rw [Nat.mul_comm]

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st st' : MachineState}

/-- **A word that the walk wrote is the sum `v`.** -/
theorem sumAt_word {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat} {v : Sym} (h : sumAt S r o v = true) {b : Region} (hb : env.regions[r]? = some b) (ho : o + 8 ≤ b.2) :
    WordAt m.dmem (b.1 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  unfold sumAt at h
  split at h
  · rename_i u n hu
    rw [Bool.and_eq_true] at h
    rw [Layer.RoundAdd.XorForm.eval_eq_of_check _ h.2]
    exact wordAt_of_bytesAt (hm.bytesAt_write (r := r) (b := b.1) (sz := b.2) hb ho (wroteAt_get h.1))
  · cases h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w wi : BitVec 64}

/-- **The wide images' block** (`3957` to `3976`). -/
theorem FoldAt.wide (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (hT : packLog a.steps ≤ 51) (hwr : a.witness.written ≤ 2 ^ (packLog a.steps - 5))
    (H : FoldAt k rt S a d m0 lines P x sp pf pv B V C w st) (cont : ∀ st' wi, WideAt k rt S a d m0 lines P x sp pf pv B V C w wi 3976 0 st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ h
  refine callocG L.calloc L.fits he A (n := 8192) (by rw [H.rdi, H.rsi]; decide) (by decide) (fun s1 N1 ↦ ?_) fun s1 N1 hz ↦ ?_
  · obtain ⟨σ1, a1⟩ := N1.at_
    refine walkO hp he a1 0 (fx := []) [] [] (nw := 0) panRun (by decide) rfl nil_ob nil_ob .nil nil_ob ⟨N1.rax, trivial⟩ trivial trivial trivial trivial fun T hT s2 W2 b2 E2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hT
    exact refuse hp he (i := 10592) ⟨b2, W2.stop⟩ pa0Run call_3956 rfl N1.null a1.pc W2.reach N1.why
  obtain ⟨σ1, a1⟩ := N1.at_
  generalize hW : reg s1.data .rax = wi at *
  have E1 := N1.eff ((w, 384) :: mBl a P B V C) fun _ h ↦ .inl h
  have H1 := H.held.eff E1 (by decide) sub
  have hs1 := H1.sizes.seg
  refine walkO hp he a1 0 (fx := []) [] [] (nw := 0) paRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial ⟨fbytes (c := a.call rt S m0) (o := 784) (v := 1) hs1, trivial⟩ trivial fun T hT s2 W2 b2 E2 ↦ ?_
  have E2 := E2 ((wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W2.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hW] at this
    exact absurd (eq_of_beq this) (hW ▸ N1.ne)
  have E12 := (E1.mono (W' := (0, 16) :: toPA.fr) (fun _ h ↦ h) (by decide)).trans (E2.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))
  have ax : ∀ {env : Env}, env.regs .rax = reg s1.data .rax → (Sym.reg .rax).eval env = wi := fun h ↦ h.trans hW
  refine cont s2 wi ⟨⟨_, b2, W2.stop⟩, H1.eff E2 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fwSame (E12.fr (R := [(800, 808)]) (by decide)) (by decide) H.m, fwSame (E12.fr (R := [(432, 440)]) (by decide)) (by decide) H.ptr, ⟨?_, ?_⟩,
    fun n hn ↦ ?_, W2.regs (.rcx, .lit 0) (by simp [toPA]), ?_, W2.regs (.rdx, .label rmfeLabel) (by simp [toPA]), (W2.regs (.r15, .reg .rax) (by simp [toPA])).trans hW, W2.regs (.r9, .lit 2) (by simp [toPA]),
    (W2.regs (.r14, fL 8) (by simp [toPA])).trans (fe (c := a.call rt S m0) H1.sk.words3.packW), fun t ht n hn ↦ ?_⟩
  · have := W2.fw (o := 304) (v := sA (fL 640) (fL 640)) (by simp [toPA]) (by rw [ev_add, fe' (c := a.call rt S m0) H1.sizes.written, ofNat_add64])
    have hp2 : 2 ^ (packLog a.steps - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rwa [Nat.two_mul]
  · have := W2.fw (o := 864) (v := sA (fL 1040) (s8 (fL 816))) (by simp [toPA]) (by rw [ev_add, fe (c := a.call rt S m0) H1.sizes.table.1, ev_s8 (fe' (c := a.call rt S m0) H1.sizes.table.2)])
    rw [← lf_eq, show 8 * (4800 * nRows a) = 38400 * nRows a by omega] at this
    exact this
  · have h1 : ∀ n < 48, offR [(1984 + 8 * n, 1984 + 8 * n + 8)] ((0, 16) :: toPA.fr) = true := by decide
    exact fwSame (E12.fr (h1 n hn)) (by simp [inR]) (H.fold n hn)
  · refine (W2.regs (.rax, sA (.lit 6144) (.reg .rax)) (by simp [toPA])).trans ?_
    rw [ev_add, ax rfl, BitVec.add_comm]
    rfl
  · rw [ite_eq_right (by omega)]
    have h0 : WordAt s1.data.dmem (wi + BitVec.ofNat 64 (imO t n)) 8 0 := by
      exact wordAt_zero hz (by unfold imO; omega)
    exact E2.word (b := (wi, 8192)) (List.mem_cons_self ..) (show imO t n + 8 ≤ 8192 by unfold imO; omega) h0

/-- The environment of a pack's walk. -/
abbrev pbE (k : Nat) (c : LCall) (wi : BitVec 64) (m : MachineData) : Env := oE m c [.tbl rmfeLabel 2116] [⟨(wi, 8192), 0, 8192⟩] [] (k + 0)

/-- **A pack** of the loop at `3976`. -/
theorem WideAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {q : Nat} (H : WideAt k rt S a d m0 lines P x sp pf pv B V C w wi 3976 q st) (hq : q < 16)
    (cont : ∀ st', WideAt k rt S a d m0 lines P x sp pf pv B V C w wi (if q = 15 then 4008 else 3976) (q + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hne : ∀ {b : Region}, b ∈ (w, 384) :: mBl a P B V C → (wi, 8192) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  have b0 : wi + BitVec.ofNat 64 0 = wi := BitVec.add_zero _
  have hpt : ∀ n : Nat, (Sym.ptr 2 (n : Int)).eval (pbE k (a.call rt S m0) wi st.data) = wi + BitVec.ofNat 64 n := fun n ↦ by
    show (wi + BitVec.ofNat 64 0) + BitVec.ofInt 64 (n : Int) = _
    rw [b0, BitVec.ofInt_natCast]
  have hlab : ∀ m : MachineData, (Sym.ptr 1 0).eval (pbE k (a.call rt S m0) wi m) = addrOf rmfeLabel := fun m ↦ by
    show addrOf rmfeLabel + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  refine walkO hp he A 0 (fx := [.tbl rmfeLabel 2116]) [⟨(wi, 8192), 0, 8192⟩] [] (nw := 1) (Ts := [toPB q]) (pbRun hq) ?_ rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (List.mem_cons_self ..), (show 0 < 8192 by decide), (show 0 + 8192 ≤ 8192 by decide)⟩) nil_ob (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    ⟨H.rcx, H.rax.trans (hpt _).symm, H.rdx.trans (hlab _).symm, H.r15.trans ((hpt 0).trans b0).symm, H.r9, trivial⟩ trivial trivial (allOf_append ?_ (allOf_of fun w' hw' ↦ ?_)) trivial fun T hT s1 W1 b1 E1 ↦ ?_
  · have h1 : (Fx.tbl rmfeLabel 2116).okB = true := by heavy_decide
    have h2 : ∀ q < 16, [toPB q].all (toOk 1 1 0) = true := by decide
    rw [Bool.and_eq_true]
    exact ⟨by simpa using h1, h2 q hq⟩
  · exact ctW1_ok (r := 1) (n := 4) (bs := rmBs) (b := addrOf rmfeLabel) (by decide) rfl (A.run.tableAt he rm_mem).1 16 2048 (by rw [rm_len]; decide)
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hw'
    have hn := List.mem_range.mp hn
    have := H.wide (n / 16) (by omega) (16 * q + n % 16) (by omega)
    rw [ite_eq_right (by omega)] at this
    intro i hi
    have := WordAt.byte this hi
    rw [Prove.add_add_ofNat] at this
    show st.data.dmem.get? (wi + BitVec.ofNat 64 0 + BitVec.ofNat 64 _) = _
    rw [b0]
    refine this.trans ?_
    simp [NativeRustcX64.Sym.byteOf, Sym.eval]
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun b hb ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact hne hb⟩
  have hfr : ∀ n < 48, offR [(1984 + 8 * n, 1984 + 8 * n + 8)] [(0, 16)] = true := by decide
  have rg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toPB q).regs → reg s1.data r = v.eval (pbE k (a.call rt S m0) wi st.data) := fun h ↦ W1.regs _ h
  refine cont s1 ⟨⟨_, b1, W1.stop⟩, H.held.eff E1 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h, fwSame (E1.fr (R := [(800, 808)]) (by decide)) (by decide) H.m, fwSame (E1.fr (R := [(432, 440)]) (by decide)) (by decide) H.ptr,
    ⟨fwSame (E1.fr (R := [(288, 296)]) (by decide)) (by decide) H.words.live, fwSame (E1.fr (R := [(848, 856)]) (by decide)) (by decide) H.words.top⟩, fun n hn ↦ fwSame (E1.fr (hfr n hn)) (by simp [inR]) (H.fold n hn),
    rg (v := .lit (q + 1)) (by simp [toPB]), (rg (v := .ptr 2 (6144 + 128 * (q + 1))) (by simp [toPB])).trans (by rw [← hpt]; push_cast; rfl), (rg (v := .ptr 1 0) (by simp [toPB])).trans (hlab _), (rg (v := .ptr 2 0) (by simp [toPB])).trans ((hpt 0).trans b0),
    rg (v := .lit 2) (by simp [toPB]), (rg (v := .reg .r14) (by simp [toPB])).trans H.r14, fun t ht n hn ↦ ?_⟩
  by_cases h : 16 * q ≤ n ∧ n < 16 * q + 16
  · rw [ite_eq_left (by omega)]
    obtain ⟨S1, hm1, hmore⟩ := W1.raw
    have := List.all_eq_true.mp hmore (16 * t + (n - 16 * q)) (List.mem_range.mpr (by omega))
    rw [show (16 * t + (n - 16 * q)) / 16 = t by omega, show (16 * t + (n - 16 * q)) % 16 = n - 16 * q by omega, show 16 * q + (n - 16 * q) = n by omega] at this
    have hw := sumAt_word hm1 this (b := (wi + BitVec.ofNat 64 0, 8192)) rfl (show imO t n + 8 ≤ 8192 by unfold imO; omega)
    rw [imS_val hq (by omega) ht fun n hn ↦ fe' (c := a.call rt S m0) (H.fold n hn), show 16 * q + (n - 16 * q) = n by omega] at hw
    simp only [b0] at hw
    exact hw
  · have e : (if n < 16 * (q + 1) then wiW x t n else 0) = if n < 16 * q then wiW x t n else 0 := by
      by_cases h1 : n < 16 * q
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    rw [e]
    refine hp_word he A.run W1 (r := 2) (b := (wi, 8192)) rfl (by show some (wi + BitVec.ofNat 64 0, 8192) = _; rw [b0]) (.inl (List.mem_cons_self ..)) (show imO t n + 8 ≤ 8192 by unfold imO; omega) (fun i hi ab hab hin ↦ ?_) (H.wide t ht n hn)
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hab
    unfold imO at hin
    simp only at hin
    omega

/-- **All packs.** -/
theorem WideAt.loop (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (cont : ∀ st', WideAt k rt S a d m0 lines P x sp pf pv B V C w wi 4008 16 st' → Goes k s0 M st') :
    ∀ {n q : Nat} {st : MachineState}, q + n = 16 → 0 < n → WideAt k rt S a d m0 lines P x sp pf pv B V C w wi 3976 q st → Goes k s0 M st := by
  intro n
  induction n with
  | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro q st hqn _ H
    refine H.turn hp he (by omega) fun st' H' ↦ ?_
    by_cases h : q = 15
    · subst h; exact cont st' H'
    · rw [ite_eq_right h] at H'
      exact ih (by omega) (by omega) H'

/-- **From the call of `calloc` for the images to the reduced images** (`3957` to `4054`). -/
theorem FoldAt.images (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (hT : packLog a.steps ≤ 51) (hwr : a.witness.written ≤ 2 ^ (packLog a.steps - 5))
    (H : FoldAt k rt S a d m0 lines P x sp pf pv B V C w st) (cont : ∀ st' wi rd, ImgAt k rt S a d m0 lines P x sp pf pv B V C w wi rd st' → Goes k s0 M st') : Goes k s0 M st := by
  refine H.wide hp he L hT hwr fun s1 wi H1 ↦ H1.loop hp he (fun s2 H2 ↦ ?_) (n := 16) (by decide) (by decide)
  obtain ⟨σ, A⟩ := H2.at_
  refine walkO hp he A 4012 (fx := [.got "calloc"]) [] [] (nw := 0) pcRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial trivial trivial fun T hT' s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT'
  have A3 := W3.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E3 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) ((0, 16) :: toPC.fr) s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  have sg3 : FW m0 s3.data 456 2 := by
    have := W3.fw (o := 472) (v := .reg .r9) (by simp [toPC]) H2.r9
    rwa [← lf_eq] at this
  refine callocG L.calloc L.fits he A3 (n := 6144) (by rw [show reg s3.data .rdi = _ from W3.regs (.rdi, .lit 6144) (by simp [toPC]), show reg s3.data .rsi = _ from W3.regs (.rsi, .lit 1) (by simp [toPC])]; exact (by decide : (BitVec.ofNat 64 6144).toNat * (BitVec.ofNat 64 1).toNat = 6144)) (by decide)
    (fun s4 N4 ↦ ?_) fun s4 N4 _ ↦ ?_
  · obtain ⟨σ4, a4⟩ := N4.at_
    refine walkO hp he a4 0 (fx := []) [] [] (nw := 0) pdRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial trivial trivial fun T hT s5 W5 b5 E5 ↦ ?_
    rcases List.mem_cons.mp hT with rfl | hT
    · have := W5.conds (raxZ, false) (by simp [toPD])
      rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from N4.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hT
      exact refuse hp he (i := 10599) ⟨b5, W5.stop⟩ pd0Run call_4011 rfl N4.null a4.pc W5.reach N4.why
  obtain ⟨σ4, a4⟩ := N4.at_
  generalize hR : reg s4.data .rax = rd at *
  have E4 := N4.eff ((wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ .inl h
  refine walkO hp he a4 0 (fx := []) [] [] (nw := 0) pdRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial trivial trivial fun T hT s5 W5 b5 E5 ↦ ?_
  have E5 := E5 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W5.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hR] at this
    exact absurd (eq_of_beq this) (hR ▸ N4.ne)
  have E5 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s4.data.dmem s5.data.dmem := E5.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)
  have E45 := E4.trans E5
  have E35 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) ((0, 16) :: toPC.fr) s2.data.dmem s5.data.dmem := E3.trans (E45.mono (fun _ h ↦ h) (by decide))
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (wi, 8192) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have H5 := H2.held.eff E35 (by decide) sub
  have A5 : AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ4 4021 s5 := ⟨b5, W5.stop⟩
  have hne : ∀ {b : Region}, b ∈ (wi, 8192) :: (w, 384) :: mBl a P B V C → (rd, 6144) ≠ b := fun hb ↦ ne_bl A5.run (l := []) rfl hb
  have r5 : ∀ {r : Reg64}, calleeSaved r = true → (r = .r14 ∨ r = .r15) → reg s5.data r = reg s2.data r := fun {r} h1 h2 ↦ by
    have e3 : reg s3.data r = reg s2.data r := W3.regs (r, .reg r) (by rcases h2 with rfl | rfl <;> simp [toPC])
    have e5 : reg s5.data r = reg s4.data r := W5.regs (r, .reg r) (by rcases h2 with rfl | rfl <;> simp [toPD])
    rw [e5, N4.saved r h1, e3]
  have wi5 : ∀ t < 4, ∀ n < 256, WordAt s5.data.dmem (wi + BitVec.ofNat 64 (imO t n)) 8 (wiW x t n) := fun t ht n hn ↦ by
    have := H2.wide t ht n hn
    rw [ite_eq_left (by omega)] at this
    exact E35.word (b := (wi, 8192)) (List.mem_cons_self ..) (show imO t n + 8 ≤ 8192 by unfold imO; omega) this
  obtain ⟨cm, cb, cbl⟩ := H5.sk.consts
  obtain ⟨cm4, cb4, -⟩ := (H2.held.eff (E3.trans (E4.mono (fun _ h ↦ h) (by decide))) (by decide) sub).sk.consts
  obtain ⟨S5, hm5, hmore5⟩ := W5.raw
  have ln : ∀ {r : RegMm} {o v : Nat} {j : Nat}, j < 4 → laneIs S5 r j (· = fL o) = true → FW m0 s4.data o v → lane64 (s5.data.zmms.get512 r) j = BitVec.ofNat 64 v := fun hj h hw ↦ by
    obtain ⟨_, p, e⟩ := laneIs_get h (by omega) hm5
    rw [of_decide_eq_true p] at e
    exact e.trans (fe' (c := a.call rt S m0) hw)
  have hmore5 : ∀ j < 4, (laneIs S5 .mm0 j (· = fL 1640) && laneIs S5 .mm1 j (· = fL 1616) && laneIs S5 .mm2 j (· = fL 1608) && laneIs S5 .mm3 j (· = fL 1600)) = true := fun j hj ↦ List.all_eq_true.mp hmore5 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at hmore5
  have rep : ∀ {env : Env} {r : RegMm} {o v : Nat}, (∀ j < 4, lane64 (s5.data.zmms.get512 r) j = BitVec.ofNat 64 v) → (fL o).eval env = BitVec.ofNat 64 v →
      ∀ j (hj : j < (List.replicate 4 (fL o)).length), lane64 (s5.data.zmms.get512 r) j = ((List.replicate 4 (fL o))[j]).eval env := fun h1 h2 j hj ↦ by
    rw [List.getElem_replicate, h2]
    exact h1 j (by simpa using hj)
  have b0 : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := fun _ ↦ BitVec.add_zero _
  refine walkO hp he A5 0 (fx := []) [⟨(rd, 6144), 0, 6144⟩] [⟨(wi, 8192), 0, 8192⟩] (nw := 1) peRun (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (List.mem_cons_self ..), (show 0 < 6144 by decide), (show 0 + 6144 ≤ 6144 by decide)⟩)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 8192 by decide), (show 0 + 8192 ≤ 8192 by decide)⟩) (List.pairwise_singleton _ _)
    (fun x hx y hy ↦ by obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact hne (List.mem_cons_self ..))
    ⟨W5.regs (.rcx, .lit 4096) (by simp [toPD]), ((W5.regs (.rax, .reg .rax) (by simp [toPD])).trans hR).trans ?_, ((r5 rfl (.inr rfl)).trans H2.r15).trans ?_, trivial⟩ trivial
    ⟨vecOk_ln (fun _ _ ↦ rfl) (rep (fun j hj ↦ ln hj (hmore5 j hj).1.1.1 cb4) (fe' (c := a.call rt S m0) cb)), vecOk_ln (fun _ _ ↦ rfl) (rep (fun j hj ↦ ln hj (hmore5 j hj).1.1.2 (cm4 2 (by decide)).1) (fe' (c := a.call rt S m0) (cm 2 (by decide)).1)),
      vecOk_ln (fun _ _ ↦ rfl) (rep (fun j hj ↦ ln hj (hmore5 j hj).1.2 (cm4 1 (by decide)).1) (fe' (c := a.call rt S m0) (cm 1 (by decide)).1)), vecOk_ln (fun _ _ ↦ rfl) (rep (fun j hj ↦ ln hj (hmore5 j hj).2 (cm4 0 (by decide)).1) (fe' (c := a.call rt S m0) (cm 0 (by decide)).1)), trivial⟩
    trivial trivial fun T hT s6 W6 b6 E6 ↦ ?_
  · show rd = rd + BitVec.ofNat 64 0 + BitVec.ofInt 64 0
    rw [b0]; exact (BitVec.add_zero _).symm
  · show wi = wi + BitVec.ofNat 64 0 + BitVec.ofInt 64 0
    rw [b0]; exact (BitVec.add_zero _).symm
  obtain rfl := List.mem_singleton.mp hT
  have E6 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s5.data.dmem s6.data.dmem := E6 _ fun b hb ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact hne hb⟩
  have E56 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) ((0, 16) :: toPC.fr) s2.data.dmem s6.data.dmem := E35.trans (E6.mono (fun _ h ↦ h) (by decide))
  refine cont s6 wi rd ⟨⟨_, b6, W6.stop⟩, H5.eff E6 (by decide) sub, fwSame (E56.fr (R := [(800, 808)]) (by decide)) (by decide) H2.m, fwSame (E56.fr (R := [(432, 440)]) (by decide)) (by decide) H2.ptr,
    ⟨fwSame (E56.fr (R := [(288, 296)]) (by decide)) (by decide) H2.words.live, fwSame (E56.fr (R := [(848, 856)]) (by decide)) (by decide) H2.words.top⟩, fwSame ((E45.trans E6).fr (R := [(456, 464)]) (by decide)) (by decide) sg3,
    (W6.regs (.rax, .ptr 1 0) (by simp [toPE])).trans ?_, (W6.regs (.r15, .ptr 2 0) (by simp [toPE])).trans ?_, (W6.regs (.r14, .reg .r14) (by simp [toPE])).trans ((r5 rfl (.inl rfl)).trans H2.r14), ?_, fun t ht n hn ↦ ?_⟩
  · show rd + BitVec.ofNat 64 0 + BitVec.ofInt 64 0 = rd
    rw [b0]; exact BitVec.add_zero _
  · show wi + BitVec.ofNat 64 0 + BitVec.ofInt 64 0 = wi
    rw [b0]; exact BitVec.add_zero _
  · refine (W6.regs (.r8, .reg .r8) (by simp [toPE])).trans ((W5.regs (.r8, .ptr 0 11472) (by simp [toPD])).trans ?_)
    rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]
    exact ev_ptr0 (c := a.call rt S m0) 11472
  · obtain ⟨S6, hm6, hmore6⟩ := W6.raw
    have := List.all_eq_true.mp (List.all_eq_true.mp hmore6 n (List.mem_range.mpr hn)) t (List.mem_range.mpr ht)
    have hw := sumAt_word hm6 this (b := (rd + BitVec.ofNat 64 0, 6144)) rfl (show imO t n + 8 ≤ 6144 by unfold imO; omega)
    simp only [b0] at hw
    have hF : ConstsOk (oE s5.data (a.call rt S m0) [] [⟨(rd, 6144), 0, 6144⟩] [⟨(wi, 8192), 0, 8192⟩] (k + 0)) (fieldOf (basisAt x.s) x.s) (fL 1640) (fun t ↦ fL (1600 + 8 * t)) :=
      ⟨by rw [fe' (c := a.call rt S m0) cb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cbl], fun i hi ↦ by rw [fe' (c := a.call rt S m0) (cm i hi).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm i hi).2]⟩
    have hwl : ∀ j ≤ 3, wiW x j n < 2 ^ 64 := fun j hj ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (wi5 j (by omega) n hn)
    have hl : ∀ j ≤ 3, (Sym.load 2 (imO j n) 8).eval (oE s5.data (a.call rt S m0) [] [⟨(rd, 6144), 0, 6144⟩] [⟨(wi, 8192), 0, 8192⟩] (k + 0)) = BitVec.ofNat 64 (wiW x j n) := fun j hj ↦
      ProverX64V3Clmul.Trace.eval_load (r := 2) (by rw [Env.base_eq (b := wi + BitVec.ofNat 64 0) (n := 8192) rfl, b0]; exact wi5 j (by omega) n hn)
    rw [rdS, eval_reduceS (P := fun j ↦ BitVec.ofNat 64 (wiW x j n)) hl ht, Layer.RoundAdd.reduceLane_toNat _ hF.b2 hF.md _ ht] at hw
    rw [rdW_eq x ht hn]
    have e : (fieldOf (basisAt x.s) x.s).reduce4 (fun j ↦ (BitVec.ofNat 64 (wiW x j n)).toNat) t = (fieldOf (basisAt x.s) x.s).reduce4 (fun j ↦ wiW x j n) t :=
      Layer.FoldPass.reduce4_congr _ (fun j hj ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hwl j (by omega))]) ht
    rwa [e] at hw

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.FoldAt.images
