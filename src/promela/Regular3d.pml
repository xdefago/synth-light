#ifndef __ALGORITHMS_PML__
#define __ALGORITHMS_PML__
#  define ALGO_NAME      "ALGO_SYNTH_Regular3d"
#  define Algorithm(o,c) Alg_Synth(o,c)
#  define MAX_COLOR      (4)
#  define NUM_COLORS     (3)
inline Alg_Synth(obs, command)
{
command.move = STAY;
command.new_color = obs.color.me;
if
    :: (obs.color.me == BLACK) -> command.new_color = RED
    :: (obs.color.me == RED) ->
    if
        :: (obs.color.other == RED) -> command.new_color = YELLOW
        :: (obs.color.other == YELLOW) -> command.move = TO_OTHER
        :: else -> skip
    fi
    :: (obs.color.me == YELLOW) ->
    if
        :: (obs.color.other == YELLOW) -> command.new_color = BLACK
        :: (obs.color.other == BLACK) -> command.move = TO_OTHER
        :: else -> skip
    fi
    :: else -> command.new_color = BLACK
fi
}
#endif
